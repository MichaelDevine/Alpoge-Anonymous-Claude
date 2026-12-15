import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {k : ℕ}

theorem IsMvpolyPolyCoeffNeZeroPred {κ : Type} {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w : ℕ} (polynomial_rings_lt_lem_158 : 0 < w) {x : κ → ℂ} {P : MvPolynomial κ ℂ} {t : ℂ}
    (h : (R.scaleRoots (P ^ w)).eval₂ (eval x) (t ^ w) = 0) :
    ‖t‖ ≤ (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ_comm,
    Polynomial.coeff_scaleRoots_natDegree, m.leadingCoeff, map_one, one_mul] at h
  have s0 : 0 ≤ ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖ := by positivity
  have := W.ArtinGaloisNs3004.matrix_linear_exists_of_poly_lem _ id _ _ ((1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ ^ w) _ (by positivity)
    (fun i => Finset.mem_range.1) (fun i hi => by
      rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ‖eval x (R.coeff i)‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))))
        (by positivity)) h
  rw [norm_pow, Finset.card_range, ← mul_assoc] at this
  refine le_of_pow_le_pow_left₀ polynomial_rings_lt_lem_158.ne' (by positivity) (this.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) polynomial_rings_lt_lem_158.ne') (by positivity)
theorem matrixLinearDef_1292 {ι : Type} (s : Finset ι) {a : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i, a i ∈ D.IsNormAbsExistsPred8) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ D.X, 1 + ∑ i ∈ s, ‖a i y‖ ≤ C * (1 + ‖y‖) ^ j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s n ih =>
    obtain ⟨⟨C, j, p⟩, -, C', j', q⟩ := ih, h i
    have k : ∀ (C : ℝ) (y : IsPolynomialRingsEqPred490 D.n ℝ) {i}, i ≤ j + j' → C * (1 + ‖y‖) ^ i ≤ |C| * (1 + ‖y‖) ^ (j + j') := fun C y i l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (matrix_linear_le_lem_14 y) l) (by positivity) (abs_nonneg C)
    exact ⟨|C| + |C'|, j + j', fun y m => by
      rw [Finset.sum_cons, add_mul]
      linarith [p y m, q y m, k C y (Nat.le_add_right j j'), k C' y (Nat.le_add_left j' j)]⟩
theorem mvpoly_poly_ne_zero_lem_320 (norm_sum_exists_of_card_lem : IsDiffContNormExistsPred) (cn : IsDiffAbsExistsPred) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (ir : D.IsMvpolyPolyEqZeroPred22 D.X) (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) {κ : Type} {s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}
    (hs : ∀ i, (s · i) ∈ D.IsNormAbsExistsPred8) {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w a : ℕ} (polynomial_rings_lt_lem_158 : 0 < w) {P : MvPolynomial κ ℂ}
    {φ p : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (f : CoreArithmeticStepNs2 D Γ 1 (k + a) φ) (q : CoreArithmeticStepNs2 D Γ 1 a p) (e : ∀ y ∈ D.X, p y = eval (s y) P) (p0 : ¬ ∀ y ∈ D.X, p y = 0)
    (h : ∀ y ∈ D.X, (R.scaleRoots (P ^ w)).eval₂ (eval (s y)) (φ y ^ w) = 0) : ∃ u, CoreArithmeticStepNs2 D Γ 1 k u ∧ ∀ y ∈ D.X, φ y = u y * p y := by
  have cm := fun i => matrix_linear_mem_of_coeff_lem (CoreArithmeticNs3660 D) hs (R.coeff i)
  obtain ⟨C, j, b⟩ := matrixLinearDef_1292 (Finset.range R.natDegree) cm
  rw [core_arithmetic_iff_lem_556] at f q
  obtain ⟨ψ, a1, a2⟩ := norm_sum_exists_of_card_lem _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected ((polynomial_rings_iff_lem_422 c).1 f.1.1) ((polynomial_rings_iff_lem_422 c).1 q.1.1)
    (by_contra fun z => p0 fun y m => by_contra fun n => z ⟨_, (c.bij.2 y m).1, by rwa [(c.bij.2 y m).2.1]⟩) fun v core_arithmetic_eq_lem_15176 => by
      have := (c.matrix_linear_eq_lem_6810.1 v core_arithmetic_eq_lem_15176).continuousAt
      have t : ContinuousAt (fun v => C * (1 + ‖c.pt v‖) ^ j) v := by fun_prop
      refine ⟨(R.natDegree + 1) * (C * (1 + ‖c.pt v‖) ^ j + 1), ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)), c.op.1.mem_nhds core_arithmetic_eq_lem_15176] with x x1 core_arithmetic_le_lem_5742
      have core_arithmetic_le_lem_5916 := (c.bij.1 x core_arithmetic_le_lem_5742).1
      rw [e _ core_arithmetic_le_lem_5916]
      exact (IsMvpolyPolyCoeffNeZeroPred m polynomial_rings_lt_lem_158 (h _ core_arithmetic_le_lem_5916)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b _ core_arithmetic_le_lem_5916).trans x1.le)
        (by positivity)) (norm_nonneg _))
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ : ∃ u, D.ComplexAnalyticNs154 u ∧ ∀ y ∈ D.X, φ y = u y * p y := ⟨fun y => ψ (c.cd y), (polynomial_rings_iff_lem_422 c).2 (a1.congr fun v core_arithmetic_eq_lem_15176 =>
    congrArg ψ (c.bij.1 v core_arithmetic_eq_lem_15176).2), fun y m => by simpa only [(c.bij.2 y m).2.1] using a2 _ (c.bij.2 y m).1⟩
  have hp : ∀ n, D.ComplexAnalyticNs154 (u ^ n) := fun n => n.rec (one_mem (CoreArithmeticNs3660 D)).1 fun n i => matrix_linear_eq_lem_1380 i u1
  have wittMvpolyPolyDef_84 : u ∈ D.IsNormAbsExistsPred8 := ⟨u1, (R.natDegree + 1) * C, j, fun y x => by
    have := (ir p _ q.1.1 (sum_eq_of_matrix_lem_268 (fun i => matrix_linear_eq_lem_1380 (cm i).1 (hp (w * i))) (Finset.range (R.natDegree + 1))) fun y x => by
      have := h y x
      rw [core_arithmetic_eq_lem_20322 y x, mul_pow, mul_comm, e y x, ← map_pow, Polynomial.scaleRoots_eval₂_mul, map_pow, ← e y x,
        Polynomial.eval₂_eq_sum_range] at this
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun z => eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero z))).resolve_left p0 y x
    have := IsMvpolyPolyCoeffNeZeroPred (P := 1) (t := u y) (x := s y) m polynomial_rings_lt_lem_158 (by
      rw [one_pow, Polynomial.scaleRoots_one, Polynomial.eval₂_eq_sum_range]
      simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using this)
    rw [map_one, norm_one, mul_one] at this
    exact this.trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_left (b y x) (by positivity))⟩
  refine ⟨u, core_arithmetic_iff_lem_556.2 ⟨wittMvpolyPolyDef_84, fun γ g y x => sub_eq_zero.1 ((ir p _ q.1.1 ((CoreArithmeticNs3660 D).sub_mem (core_arithmetic_mem_lem_998 c (polynomial_rings_eq_lem_90 (L g)) wittMvpolyPolyDef_84)
    ((CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).pow_mem (det_norm_ne_zero_lem cn (IsAbsPropPred2 D γ)) k) wittMvpolyPolyDef_84)).1 fun y x => ?_).resolve_left p0 y x)⟩, core_arithmetic_eq_lem_20322⟩
  have := f.2 γ g y x
  rw [core_arithmetic_eq_lem_20322 y x, core_arithmetic_eq_lem_20322 _ (polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (L g)) x), q.2 γ g y x] at this
  refine mul_left_cancel₀ (pow_ne_zero a (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 (L g)) x).1) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination this
section
variable (D Γ) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (η : ℝ) (B T : ℕ)
abbrev MatrixLinearNs2280 := {p : Fin 2 × CoreArithmeticNs1920 D.n ℚ × IsPolynomialRingsEqPred490 D.n ℝ // SchemesCurvesNs922 D B (t p.1) p.2.1 ∧ p.2.2 ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 p.2.1)}
def matrix_linear_iff_lem_120 (f : CoreArithmeticNs1898 D) : MatrixLinearNs2280 D t B → ℂ := fun p => f p.1.1 p.1.2.1 p.1.2.2
def convexMeasureDef_652 : coreArithmeticDef_1030 D →ₐ[ℂ] MatrixLinearNs2280 D t B → ℂ := Pi.algHom ℂ _ fun p => abs_mem_lem_212 ⟨_, p.2.2.1⟩
def MatrixLinearNs1090 (k : ℕ) : Submodule ℂ (MatrixLinearNs2280 D t B → ℂ) where
  carrier := matrix_linear_iff_lem_120 D t B '' {f | WittSubspaceNs580 D y₀ t η Γ B T k f}
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun i l m y x => ⟨matrix_linear_prop_lem_1496 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· + ·)
      ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (mul_add _ _ _).symm⟩, fun l x p q =>
        congrArg₂ (· + ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
  zero_mem' := ⟨0, ⟨fun _ _ _ _ _ => ⟨matrix_linear_eq_lem_3286, fun _ _ => (mul_zero _).symm⟩, fun _ _ _ _ => rfl⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, a, rfl⟩
    exact ⟨c • f, ⟨fun i l m y x => ⟨matrix_linear_prop_lem_1760 (a.1 i l m y x).1 c, fun γ h => (congrArg (c * ·)
      ((a.1 i l m y x).2 γ h)).trans (mul_left_comm _ _ _)⟩, fun l x p q => congrArg (c * ·) (a.2 l x p q)⟩, rfl⟩
variable {D Γ y₀ t η B T}
theorem matrix_linear_mem_lem_504 {a b : ℕ} {x y : MatrixLinearNs2280 D t B → ℂ} (p : x ∈ MatrixLinearNs1090 D Γ y₀ t η B T a) (q : y ∈ MatrixLinearNs1090 D Γ y₀ t η B T b) :
    x * y ∈ MatrixLinearNs1090 D Γ y₀ t η B T (a + b) := by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := p, q
  exact ⟨f * g, ⟨fun i l m y x => ⟨matrix_linear_prop_lem_1702 (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· * ·)
    ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩, fun l x p q =>
      congrArg₂ (· * ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
theorem matrix_linear_mem_lem_1474 (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) {x : coreArithmeticDef_1030 D} (p : x ∈ matrixDef_724 D Γ k) : convexMeasureDef_652 D t B x ∈ MatrixLinearNs1090 D Γ y₀ t η B T k := by
  obtain ⟨f, a, rfl⟩ := matrix_linear_exists_lem_40 L p
  exact ⟨fun _ _ => f, ⟨fun _ l _ _ x => ⟨matrix_linear_eq_lem_9966 a.1 l, fun γ h => matrix_linear_eq_lem_7204 a h x.1⟩, fun _ _ _ _ => rfl⟩, rfl⟩
theorem matrix_linear_eq_lem_4432 {f : CoreArithmeticNs1898 D} (h : WittSubspaceNs580 D y₀ t η Γ B T k f) {i l} (m : SchemesCurvesNs922 D B (t i) l) (n : (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).Nonempty) : CoreArithmeticStepNs2 D Γ l k (f i l) :=
  ⟨(h.1 i l m _ n.choose_spec).1, fun γ g e y x => by
    have := (h.1 i l m y x).2 γ g
    rwa [e, mul_assoc, (matrix_linear_mem_lem_2120 γ).1, mul_one] at this⟩
end

theorem core_arithmetic_exists_of_log_surj_lem (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsNormAbsLtPred : IsAbsExistsPred366) (matrix_linear_prop_lem_1800 : IsTensorLiouvilleExistsPred30) (fs : IsMatrixNormExistsPred) (matrixDetMatrixDef_20 : IsCardExistsPred108) (core_arithmetic_eq_lem_9302 : IsExpNormExistsPred6) (low : IsLogExpExistsPred4) (prop_fld_372 : IsSumExistsPred116)
    (norm_sum_exists_of_card_lem : IsDiffContNormExistsPred) : IsMeasurableAbsEqZeroPred := fun η val_fld_3528 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := IsNormAbsLtPred D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := matrix_linear_prop_lem_1800 n, matrixDetMatrixDef_20 D₀ C.matrix_linear_eq_lem_14106.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, h_step_hyp_20200, _, -, h5⟩ := core_arithmetic_eq_lem_9302 D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, prop_fld_372 η val_fld_3528 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PolynomialRingsNs1260 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + h_step_hyp_20200)) ^ n + 1 := by pb
  obtain ⟨a₂, p2⟩ : PolynomialRingsNs1260 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := by pb
  obtain ⟨a₃, core_arithmetic_ne_zero_lem_70⟩ : PolynomialRingsNs1260 fun W => artin_galois_exists_lem_488 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_hyp_20200)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * artin_galois_exists_lem_488 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_hyp_20200)) (W ^ a₁) W := by unfold artin_galois_exists_lem_488; pb
  obtain ⟨a₄, matrix_linear_le_lem_512⟩ : PolynomialRingsNs1260 fun W => (W + 2 * W ^ a₃) ^ (c₃ + h_step_hyp_20200 + 1) := by pb
  beta_reduce at p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
  refine ⟨a₄ + h_step_hyp_20200, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have CoreArithmeticNs2740 : 2 ≤ S := by omega
  have witt_subspace_eq_lem_336 := (matrix_linear_le_lem_512 S CoreArithmeticNs2740).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ h_step_hyp_20200))
  have core_arithmetic_exists_lem_182 : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + h_step_hyp_20200 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (witt_subspace_eq_lem_336.trans hB))
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have ir := complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D
  haveI := matrix_linear_prop_of_mvpoly_poly_lem_2 ir
  obtain ⟨w, r, polynomial_rings_lt_lem_158, abelianHeightsDef_260, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace abelianHeightsDef_260 : w ≤ (S + 3) ^ c₁ := abelianHeightsDef_260.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ) (h : ∀ i, CoreArithmeticStepNs2 D Γ 1 w (σ · i)), ArtinGaloisNs636 (matrixDef_724 D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl polynomial_rings_lt_lem_158 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
    refine ⟨fun x => A *ᵥ z x, fun i => core_arithmetic_iff_lem_556.2 ⟨artin_galois_lt_of_sum_lem Finset.univ fun j => (CoreArithmeticNs3660 D).smul_mem (matrix_linear_mem_lem_1776 j).1 (A i j), fun γ q y m => ?_⟩,
      tac_step_4 L.1 polynomial_rings_lt_lem_158 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • z y from funext fun j => (matrix_linear_mem_lem_1776 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := matrix_linear_exists_lem_866 s
  have en := he ▸ finrank_submodule_le_lem_8.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have linear_recurrence_eq_lem_476 : ∀ x c, x ≤ S → c ≤ c₄ + h_step_hyp_20200 → x ^ c ≤ w * S ^ (c₄ + h_step_hyp_20200) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ polynomial_rings_lt_lem_158))
  obtain ⟨u₀, ⟨u1, y₁, core_arithmetic_le_lem_1694, y2⟩, -, wittMvpolyPolyDef_84⟩ := h4 D ι X t s hn b E B _ (linear_recurrence_eq_lem_476 _ _ (by omega) (by omega))
  replace u1 : CoreArithmeticStepNs2 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : ArtinGaloisNs1316 (matrixDef_724 D Γ) (MatrixLinearNs1090 D Γ (coreArithmeticDef_224 ι y₀) t η B (B ^ (a₄ + h_step_hyp_20200))) (convexMeasureDef_652 D t B) (mk u1) (w * S ^ (c₄ + h_step_hyp_20200)) (S ^ a₃) := {
    mul := matrix_linear_mem_lem_504
    res := matrix_linear_mem_lem_1474 L.1
    mem := ⟨matrix_linear_mem_lem_710 u1, fun z => y2 (congrArg (abs_mem_lem_212 ⟨y₁, core_arithmetic_le_lem_1694⟩) z)⟩
    core_arithmetic_eq_lem_9302 := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := matrix_linear_exists_lem_40 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (core_arithmetic_exists_lem_182 _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    prop_fld_372 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + h_step_hyp_20200) + (w * S ^ (c₄ + h_step_hyp_20200) + j))).1
      obtain ⟨z, matrix_linear_mem_lem_1776, -⟩ := lin_indep_eq_lem_52 L.1 (Module.finBasis ℂ (matrixDef_724 D Γ (w * S ^ (c₄ + h_step_hyp_20200) + (w * S ^ (c₄ + h_step_hyp_20200) + j))))
      choose g' g1 g2 using m
      have IsMvpolyPolyCardExistsPred10 : ∀ x, ∃ (C : ℝ) (g'' : CoreArithmeticNs1898 D), C ≠ 0 ∧ (WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ h_step_hyp_20200) _ g'' ∧ IsMatrixLinearLePred70 D t B _ g'' 1) ∧
          matrix_linear_iff_lem_120 D t B g'' = (C : ℂ) • (convexMeasureDef_652 D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : SchemesCurvesNs922 D B (t p.1) p.2) =>
          (wittMvpolyPolyDef_84 Γ Y j _ 0 _ _ L m (matrix_linear_eq_lem_4432 (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have idealDef_134 := matrix_linear_eq_lem_13000 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨matrix_linear_prop_lem_1260 (matrix_linear_eq_lem_1892 idealDef_134 matrix_linear_le_lem_686 ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (core_arithmetic_exists_lem_182 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [norm_eq_lem_242, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← core_arithmetic_eq_lem_5260 cn (L.1 v1) a.1 ((idealDef_134.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (core_arithmetic_mem_lem_44 (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using IsMvpolyPolyCardExistsPred10
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := linear_recurrence_eq_lem_476 1 0 (by omega) (by omega); omega)
        (linear_recurrence_eq_lem_476 _ _ (by omega) (by omega)) (core_arithmetic_exists_lem_182 _ _ (by omega) (by omega)) matrix_linear_mem_lem_1776 polynomial_rings_eq_lem_4406
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (mvpoly_poly_eq_lem_1986 x)))
      simp only [mul_smul, ← polynomial_rings_eq_lem_3516, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418⟩ := mvpoly_poly_ne_zero_lem_80 G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S CoreArithmeticNs2740))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul abelianHeightsDef_260 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 abelianHeightsDef_260))))).trans (p2 S CoreArithmeticNs2740)
      have : k ≤ S := by omega
      unfold artin_galois_exists_lem_488
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (core_arithmetic_ne_zero_lem_70 S CoreArithmeticNs2740))
  obtain ⟨φ, f2, rfl⟩ := matrix_linear_exists_lem_40 L.1 matrix_linear_le_lem_1950
  obtain ⟨p, linear_recurrence_eq_lem_228, matrix_linear_eq_lem_9940⟩ := matrix_linear_exists_lem_40 L.1 (G.ev r2)
  have p0 : mk linear_recurrence_eq_lem_228 ≠ 0 := fun z => matrix_linear_le_lem_238 (G.ind _ _ r2 (matrix_linear_eq_lem_9940.trans z))
  obtain ⟨u, linear_recurrence_eq_lem_836, matrix_linear_eq_lem_662⟩ := mvpoly_poly_ne_zero_lem_320 norm_sum_exists_of_card_lem cn c ir L.1 (fun i => (core_arithmetic_iff_lem_556.1 (hσ i)).1) prop_fld_2136 polynomial_rings_lt_lem_158 f2 linear_recurrence_eq_lem_228
    (fun y m => (congrArg (abs_mem_lem_212 ⟨y, m⟩) matrix_linear_eq_lem_9940).symm.trans (RingHom.congr_fun (matrix_linear_eq_lem_12834 hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (abs_mem_lem_212 ⟨y, m⟩).toRingHom prop_fld_1418
      rwa [Polynomial.hom_eval₂, matrix_linear_eq_lem_12834, map_zero, map_pow] at this
  obtain ⟨v, linear_recurrence_eq_lem_360, matrix_linear_eq_lem_8308⟩ := matrix_linear_exists_lem_40 L.1 (G.mul H.mem.1 (matrix_linear_mem_lem_710 linear_recurrence_eq_lem_228))
  refine ⟨u, _, v, linear_recurrence_eq_lem_836, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans witt_subspace_eq_lem_336)),
    ⟨linear_recurrence_eq_lem_360, by_contra fun z => mul_ne_zero H.mem.2 p0 (matrix_linear_eq_lem_8308.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have core_arithmetic_eq_lem_18972 : u₀ y * p y = v y := congrArg (abs_mem_lem_212 ⟨y, a.1⟩) matrix_linear_eq_lem_8308
  have h_eq_hyp_5750 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (matrix_linear_eq_lem_9940 ▸ val_fld_864) ⟨(i, l, y), m, a⟩
  rw [← core_arithmetic_eq_lem_18972]
  linear_combination -h_eq_hyp_5750 - u₀ y * matrix_linear_eq_lem_662 y a.1
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
