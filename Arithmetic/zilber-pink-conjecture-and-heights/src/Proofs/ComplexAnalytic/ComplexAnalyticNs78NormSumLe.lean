import Proofs.MatrixLinear.PolynomialRingsNs1498MatrixLinearEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.ComplexAnalyticNs78
section
open Finset Filter
theorem norm_sum_le_lem_80 {z : ℂ} (h : ‖z‖ ≤ 1) (N : ℕ) : 0 ≤ (∑ k ∈ range (N + 1), ∑ j ∈ range k, z ^ (j + 1)).re + 2 * (N + 1) * ‖z‖ := by
  have r : ∀ k, ∑ j ∈ range (k + 1), z ^ (j + 1) = z * (1 + ∑ j ∈ range k, z ^ (j + 1)) := fun k => by
    rw [sum_range_succ', mul_add, mul_sum, add_comm]
    simp only [← pow_succ', zero_add, pow_one, mul_one]
  obtain l | l := le_total ‖z‖ 2⁻¹
  · have b : ∀ k, ‖∑ j ∈ range k, z ^ (j + 1)‖ ≤ 2 * ‖z‖ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [r, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (norm_nonneg _)
    have := (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_card_nsmul (range (N + 1)) _ _ fun k _ => b k))
    rw [card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith [(abs_le.1 this).1]
  have a : Complex.normSq (1 + ∑ j ∈ range N, z ^ (j + 1)) ≤ 2 * (∑ k ∈ range (N + 1), ∑ j ∈ range k, z ^ (j + 1)).re + (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have : Complex.normSq (∑ j ∈ range (N + 1), z ^ (j + 1)) ≤ Complex.normSq (1 + ∑ j ∈ range N, z ^ (j + 1)) := by
        rw [r, map_mul]
        exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (by rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) h)
      rw [sum_range_succ _ (N + 1), Complex.add_re, Complex.normSq_add, map_one, one_mul, Complex.conj_re]
      push_cast
      linarith
  nlinarith [Complex.normSq_nonneg (1 + ∑ j ∈ range N, z ^ (j + 1)), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
theorem sum_exists_of_norm_lem_2 (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ) (s : Summable b) (z : b i₀ ≠ 0) (l : ∑' i, ‖b i‖ ≤ S * ‖b i₀‖) :
    ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0 := by_contra fun n => by
  have p := norm_pos_iff.2 z
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := Set.exists_max_image _ (‖b ·‖) (eventually_cofinite.1 (s.norm.tendsto_cofinite_zero.eventually_lt_const p))
    ⟨i₀, lt_irrefl _⟩
  have IsMatrixLinearLePred76 : ∀ i, ‖b i‖ ≤ ‖b m‖ := fun i => (lt_or_ge ‖b i‖ ‖b i₀‖).elim (fun h => h.le.trans (not_lt.1 m1)) fun h => log_sum_prod_exists_lem i h.not_gt
  have q := p.trans_le (IsMatrixLinearLePred76 i₀)
  have c : ∀ i, ‖b i / b m‖ ≤ 1 := fun i => by rw [norm_div]; exact div_le_one_of_le₀ (IsMatrixLinearLePred76 i) q.le
  have linear_recurrence_exists_of_matrix_lem_4 : HasSum (fun i => ‖b i / b m‖) ((∑' i, ‖b i‖) / ‖b m‖) := by simpa using s.norm.hasSum.div_const ‖b m‖
  have h : ∀ j < 8 * S ^ 2, HasSum (fun i => (b i / b m) ^ (j + 1)) 0 := fun j t => by
    have := (Summable.of_norm_bounded (f := fun i => (b i / b m) ^ (j + 1)) linear_recurrence_exists_of_matrix_lem_4.summable fun i => by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) (c i) j.succ_ne_zero).hasSum
    rwa [show ∑' i, (b i / b m) ^ (j + 1) = 0 by
      simp only [div_pow, tsum_div_const, not_not.1 fun e => n ⟨j + 1, j.succ_pos, t, e⟩, zero_div]] at this
  have k := le_hasSum ((Complex.hasSum_re (hasSum_sum (s := range (8 * S ^ 2 + 1)) fun k a => hasSum_sum (s := range k) fun j t =>
    h j (by have := mem_range.1 a; have := mem_range.1 t; omega))).add (linear_recurrence_exists_of_matrix_lem_4.mul_left (2 * (((8 * S ^ 2 : ℕ) : ℝ) + 1)))) m fun i _ => norm_sum_le_lem_80 (c i) _
  have g : (∑ k ∈ range (8 * S ^ 2 + 1), (k : ℝ)) * 2 = (8 * S ^ 2 + 1) * (8 * S ^ 2) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two (8 * S ^ 2 + 1))
    rw [Nat.add_sub_cancel] at this
    push_cast at this
    exact this
  have u := (div_le_iff₀ q).2 (l.trans (mul_le_mul_of_nonneg_left (IsMatrixLinearLePred76 i₀) (Nat.cast_nonneg S)))
  simp only [div_self (norm_pos_iff.1 q), one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, norm_one, mul_zero, Complex.zero_re,
    zero_add, Complex.re_sum, Complex.natCast_re] at k
  generalize ∑ k ∈ range (8 * S ^ 2 + 1), (k : ℝ) = T at g k
  push_cast at k
  have w : (0 : ℝ) < 8 * S ^ 2 + 1 := by positivity
  have := mul_le_mul_of_nonneg_left u w.le
  have : (8 * S ^ 2 + 1 : ℝ) * (2 * S ^ 2 + 1) ≤ (8 * S ^ 2 + 1) * S := by linarith
  nlinarith [le_of_mul_le_mul_left this w, sq_nonneg ((S : ℝ) - 1), sq_nonneg (S : ℝ)]
end
open PureShimura.Z PureShimura.Z.PolynomialRingsNs1498 Matrix MvPolynomial Filter Topology Metric
variable {s i ρ : ℕ} {p : LinearRecurrenceNs138 s} {f g : LinearRecurrenceNs138 s → ℂ} {J : Type}
theorem polynomialRingsDef_692 : AnalyticAt ℂ (submodule_eq_lem_354 s) p := analyticAt_const
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (hf : AnalyticAt ℂ f p) (l : List (Fin s)) :
    abs_lt_lem_58 (fun _ a => (2 : ℂ) • Pi.single a 1) l f =ᶠ[𝓝 p] fun w => 2 ^ l.length * abs_lt_lem_58 (submodule_eq_lem_354 s) l f w := by
  induction l with
  | nil => exact .of_forall fun w => by simp [abs_lt_lem_58]
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), core_arithmetic_exists_lem_920 (matrix_linear_eq_lem_6810 polynomialRingsDef_692 hf l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    beta_reduce
    rw [fderiv_const_mul d, map_smul, List.length_cons, pow_succ', mul_assoc]; rfl
theorem cont_eq_lem_72 (s i : ℕ) : ∃ m ≤ (i + 1) ^ (s + 1), ∀ (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (h : LinearRecurrenceNs138 s → ℂ) (f : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ) p, AnalyticAt ℂ A p →
    AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
      deriv_dvd_lem A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MatrixLinearNs36 s i) * deriv_dvd_lem (submodule_eq_lem_354 s) f p := by
  obtain ⟨m, hm⟩ := mvpoly_poly_coeff_eq_zero_lem_24 s i
  rcases s.eq_zero_or_pos with rfl | s0
  · exact ⟨0, Nat.zero_le _, fun A h f p a b c => by rw [hm A h f p a b c, det_isEmpty, one_pow, one_pow]⟩
  refine ⟨m, ?_, hm⟩
  obtain ⟨f, a, n⟩ : ∃ f : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ, (∀ μ, AnalyticAt ℂ (f μ) 0) ∧ deriv_dvd_lem (submodule_eq_lem_354 s) f 0 ≠ 0 :=
    ⟨_, fun μ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) _, core_arithmetic_ne_zero_lem_158 (x := id) analyticAt_id rfl fderiv_id⟩
  have e := hm (fun _ a => (2 : ℂ) • Pi.single a 1) (fun _ => 1) f 0 analyticAt_const analyticAt_const a
  have e1 : deriv_dvd_lem (fun _ a => (2 : ℂ) • Pi.single a 1) f 0 = (∏ ν : MatrixLinearNs36 s i, 2 ^ (abs_sum_exists_of_deg_lem ν).length) * deriv_dvd_lem (submodule_eq_lem_354 s) f 0 :=
    .trans (congrArg det (Matrix.ext fun ν μ => (matrix_linear_eq_of_mvpoly_poly_lem_4 (a μ) _).self_of_nhds)) (det_mul_column _ _)
  have e2 : (of fun a : Fin s => ((2 : ℂ) • Pi.single a 1 : LinearRecurrenceNs138 s)) = (2 : ℂ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    ext a b; simp [one_apply, Pi.single_apply, eq_comm]
  simp only [one_mul, one_pow, mul_one, e2, det_smul, det_one, Fintype.card_fin] at e
  have matrix_linear_eq_lem_9940 := mul_right_cancel₀ n (e.symm.trans e1)
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : s * m = ∑ ν : MatrixLinearNs36 s i, (abs_sum_exists_of_deg_lem ν).length := Nat.pow_right_injective le_rfl (show 2 ^ _ = 2 ^ _ by exact_mod_cast matrix_linear_eq_lem_9940)
  refine (Nat.le_mul_of_pos_left m s0).trans (matrix_linear_eq_lem_662.trans_le ((Finset.sum_le_card_nsmul _ _ (i + 1) fun ν _ =>
    ((deg_eq_lem_14 (norm_ne_zero_of_deriv_inj_lem ν)).trans_le (deg_exists_lem_6 ν)).trans i.le_succ).trans (Nat.mul_le_mul_right _ ?_)))
  exact (Fintype.card_subtype_le _).trans_eq (by simp)

theorem matrixMatrixDef_208 (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (b : MatrixLinearNs84 (submodule_eq_lem_354 s) i g p 0) : MatrixLinearNs84 (submodule_eq_lem_354 s) i (fun w => f w * g w) p 0 := by
  obtain ⟨x, h⟩ := ((List.finite_length_le (Fin s) i).image fun l => ‖abs_lt_lem_58 (submodule_eq_lem_354 s) l f p‖).bddAbove
  simpa using polynomial_rings_eq_lem_2498 polynomialRingsDef_692 hf hg (fun l e => h ⟨l, e, rfl⟩) b
def IsCoreArithmeticLtPred24 (c : Fin ρ → ℂ) (e : Fin ρ → J → LinearRecurrenceNs138 s → ℂ) (j : J) (w : LinearRecurrenceNs138 s) : ℂ := ∑ a, c a * e a j w
def CombinatoricsGraphNs1064 (F : J → LinearRecurrenceNs138 s → ℂ) (p : LinearRecurrenceNs138 s) : Prop := ∀ j, AnalyticAt ℂ (F j) p
def CoreArithmeticNs146 (e : Fin ρ → J → LinearRecurrenceNs138 s → ℂ) (p : LinearRecurrenceNs138 s) : Prop := ∀ c, (∀ j, ∀ᶠ w in 𝓝 p, IsCoreArithmeticLtPred24 c e j w = 0) → c = 0
def D (j : J) (F : J → LinearRecurrenceNs138 s → ℂ) : J ⊕ Fin s → LinearRecurrenceNs138 s → ℂ := Sum.elim F fun b => abs_lt_lem_58 (submodule_eq_lem_354 s) [b] (F j)
def W (j : J) (u F : J → LinearRecurrenceNs138 s → ℂ) (k : J ⊕ Fin s) (w : LinearRecurrenceNs138 s) : ℂ := u j w * D j F k w + -D j u k w * F j w
variable {j : J} {u F : J → LinearRecurrenceNs138 s → ℂ}
theorem complex_analytic_eq_lem_796 {e : Fin ρ → J → LinearRecurrenceNs138 s → ℂ} (h : ∀ a, CombinatoricsGraphNs1064 (e a) p) (c : Fin ρ → ℂ) : CombinatoricsGraphNs1064 (IsCoreArithmeticLtPred24 c e) p := fun j =>
  Finset.univ.analyticAt_fun_sum fun a _ => analyticAt_const.fun_mul (h a j)
theorem complex_analytic_eq_lem_248 (h : CombinatoricsGraphNs1064 F p) : CombinatoricsGraphNs1064 (D j F) p := Sum.forall.2 ⟨h, fun b => matrix_linear_eq_lem_6810 polynomialRingsDef_692 (h j) _⟩
theorem CoreArithmeticNs2938 (hu : CombinatoricsGraphNs1064 u p) (h : CombinatoricsGraphNs1064 F p) : CombinatoricsGraphNs1064 (W j u F) p := fun k => ((hu j).fun_mul (complex_analytic_eq_lem_248 h k)).fun_add ((complex_analytic_eq_lem_248 hu k).fun_neg.fun_mul (h j))
theorem coreArithmeticDef_392 {e : Fin (ρ + 1) → J → LinearRecurrenceNs138 s → ℂ} (h : ∀ a, CombinatoricsGraphNs1064 (e a) p) (c : Fin (ρ + 1) → ℂ) (k : J ⊕ Fin s) :
    IsCoreArithmeticLtPred24 (Fin.tail c) (fun a => W j (e 0) (e a.succ)) k =ᶠ[𝓝 p] W j (e 0) (IsCoreArithmeticLtPred24 c e) k := by
  have : D j (IsCoreArithmeticLtPred24 c e) k =ᶠ[𝓝 p] IsCoreArithmeticLtPred24 c (fun a => D j (e a)) k := by
    rcases k with k | k
    exacts [.rfl, matrix_linear_prop_of_mvpoly_poly_lem_16 _ c polynomialRingsDef_692 (fun a _ => h a j) _]
  filter_upwards [this] with w t
  simp only [W, t, IsCoreArithmeticLtPred24, Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Fin.tail, mul_left_comm (c _)]
  ring
theorem complex_analytic_eq_lem_662 (hu : CombinatoricsGraphNs1064 u p) (h : CombinatoricsGraphNs1064 F p) (z : ∀ j, MatrixLinearNs84 (submodule_eq_lem_354 s) (i + 1) (F j) p 0) (k : J ⊕ Fin s) : MatrixLinearNs84 (submodule_eq_lem_354 s) i (W j u F k) p 0 := fun l e => by
  have y : ∀ j, MatrixLinearNs84 (submodule_eq_lem_354 s) i (F j) p 0 := fun j l e => z j l (e.trans i.le_succ)
  have x : MatrixLinearNs84 (submodule_eq_lem_354 s) i (D j F k) p 0 := by
    rcases k with k | k
    exacts [y k, (norm_abs_iff_lem_2.1 (z j)).2 k]
  exact (congrArg _ (add polynomialRingsDef_692 ((hu j).fun_mul (complex_analytic_eq_lem_248 h k)) ((complex_analytic_eq_lem_248 hu k).fun_neg.fun_mul (h j)) l)).trans_le
    ((norm_add_le_of_le (matrixMatrixDef_208 (hu j) (complex_analytic_eq_lem_248 h k) x l e) (matrixMatrixDef_208 (complex_analytic_eq_lem_248 hu k).fun_neg (h j) (y j) l e)).trans_eq (add_zero _))
theorem CoreArithmeticNs2152 (hu : CombinatoricsGraphNs1064 u p) (h : CombinatoricsGraphNs1064 F p) (n : u j p ≠ 0) (z : F j p = 0) (w : ∀ k, ∀ᶠ x in 𝓝 p, W j u F k x = 0) (k : J) :
    ∀ᶠ x in 𝓝 p, F k x = 0 := by
  have d : ∀ k, D j F k =ᶠ[𝓝 p] fun x => D j u k x / u j x * F j x := fun k => by
    filter_upwards [w k, (hu j).continuousAt.eventually_ne n] with x a b
    rw [div_mul_eq_mul_div, eq_div_iff b]
    unfold W at a
    linear_combination a
  have y : ∀ i, MatrixLinearNs84 (submodule_eq_lem_354 s) i (F j) p 0 := fun i => by
    induction i with
    | zero => exact norm_iff_lem_40.2 (norm_eq_zero.2 z).le
    | succ i ih => exact norm_abs_iff_lem_2.2 ⟨(norm_eq_zero.2 z).le, fun b => polynomial_rings_eq_lem_3314 (d (.inr b)) (matrixMatrixDef_208 ((complex_analytic_eq_lem_248 hu _).fun_div (hu j) n) (h j) ih)⟩
  filter_upwards [d (.inl k), flat (h j) fun ν => norm_le_zero_iff.1 (y _ _ le_rfl)] with x a b
  exact a.trans (mul_eq_zero_of_right _ b)
theorem polynomialRingsDef_784 [Finite J] {e : Fin ρ → J → LinearRecurrenceNs138 s → ℂ} (h : ∀ a, CombinatoricsGraphNs1064 (e a) p) : ∀ᶠ q in 𝓝 p, ∀ a, CombinatoricsGraphNs1064 (e a) q :=
  eventually_all.2 fun a => eventually_all.2 fun j => (h a j).eventually_analyticAt
theorem core_arithmetic_eq_lem_3862 [Finite J] {e : Fin ρ → J → LinearRecurrenceNs138 s → ℂ} (h : ∀ a, CombinatoricsGraphNs1064 (e a) p) (t : CoreArithmeticNs146 e p) : ∀ᶠ q in 𝓝 p, CoreArithmeticNs146 e q := by
  obtain ⟨ε, o, b⟩ := Metric.eventually_nhds_iff_ball.1 (polynomialRingsDef_784 h)
  filter_upwards [ball_mem_nhds p o] with q m c z
  exact t c fun j => mem_of_superset (ball_mem_nhds p o) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun x a => complex_analytic_eq_lem_796 (b x a) c j) (convex_ball p ε).isPreconnected m (z j))
theorem convexMeasureDef_860 (ρ : ℕ) : ∀ (J : Type) [Finite J] (e : Fin ρ → J → LinearRecurrenceNs138 s → ℂ) p, (∀ a, CombinatoricsGraphNs1064 (e a) p) → CoreArithmeticNs146 e p →
    ∃ᶠ q in 𝓝 p, ∀ c, (∀ j, MatrixLinearNs84 (submodule_eq_lem_354 s) ρ (IsCoreArithmeticLtPred24 c e j) q 0) → c = 0 := by
  induction ρ with
  | zero => exact fun J _ e p _ _ => .of_forall fun q c _ => Subsingleton.elim _ _
  | succ ρ ih =>
    intro J _ e p h t
    have n : ∃ᶠ q in 𝓝 p, ∃ j, e 0 j q ≠ 0 := fun n => one_ne_zero (congrFun (t (Fin.cons 1 0) fun j => n.mono fun w a => by
      simp [IsCoreArithmeticLtPred24, Fin.sum_univ_succ, not_not.1 fun y => a ⟨j, y⟩]) 0)
    refine frequently_frequently_nhds.1 ((n.and_eventually ((polynomialRingsDef_784 h).and (core_arithmetic_eq_lem_3862 h t))).mono fun q ⟨⟨j, n⟩, h, t⟩ => ?_)
    refine ((ih _ (fun a => W j (e 0) (e a.succ)) q (fun a => CoreArithmeticNs2938 (h 0) (h _)) fun c z => ?_).and_eventually
      ((polynomialRingsDef_784 h).and ((h 0 j).continuousAt.eventually_ne n))).mono fun x ⟨y, h, n⟩ c z => ?_
    · refine congrArg Fin.tail (t (Fin.cons (-IsCoreArithmeticLtPred24 c (Fin.tail e) j q / e 0 j q) c) (CoreArithmeticNs2152 (h 0) (complex_analytic_eq_lem_796 h _) n ?_ fun k => (coreArithmeticDef_392 h _ k).symm.trans (z k)))
      simp [IsCoreArithmeticLtPred24, Fin.sum_univ_succ, Fin.tail, n]
    have k : ∀ a, c (Fin.succ a) = 0 := congrFun (y _ fun k => polynomial_rings_eq_lem_3314 (coreArithmeticDef_392 h c k) (complex_analytic_eq_lem_662 (h 0) (complex_analytic_eq_lem_796 h c) z k))
    have := norm_le_zero_iff.1 (z j [] (Nat.zero_le _))
    exact funext (Fin.cases (by simpa [abs_lt_lem_58, IsCoreArithmeticLtPred24, Fin.sum_univ_succ, k, n] using this) k)
theorem coreArithmeticDef_12 (s N ρ : ℕ) (e : Fin ρ → LinearRecurrenceNs138 s → ℂ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 N) (p : LinearRecurrenceNs138 s) (he : ∀ a, AnalyticAt ℂ (e a) p) (hz : AnalyticAt ℂ z p)
    (inj : Function.Injective (fderiv ℂ z p)) (ind : ∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) :
    ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : MatrixLinearNs36 s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
      deriv_dvd_lem (submodule_eq_lem_354 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0 := by
  refine ((convexMeasureDef_860 ρ Unit (fun a _ => e a) p (fun a _ => he a) fun c h => ind c (h ())).and_eventually
    ((polynomialRingsDef_784 (J := Unit) fun a _ => he a).and (hz.eventually_analyticAt.and (hz.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds inj))))).mono fun p ⟨y, he, hz, inj⟩ => ?_
  have li : LinearIndependent ℂ fun a (ν : MatrixLinearNs36 s ρ) => abs_lt_lem_58 (submodule_eq_lem_354 s) (abs_sum_exists_of_deg_lem ν) (e a) p := Fintype.linearIndependent_iff.2 fun c h =>
    congrFun (y c fun _ l m => by
      have r := List.perm_iff_count.2 (polynomial_rings_eq_lem_6436 (Finsupp.equivFunOnFinite.symm fun a => l.count a))
      obtain ⟨μ, k⟩ := sum_eq_lem_138 (((deg_eq_lem_14 _).symm.trans r.length_eq).trans_le m)
      rw [← k] at r
      exact (norm_eq_zero.2 ((combinatoricsGraphDef_24 (complex_analytic_eq_lem_796 he c ()) r).self_of_nhds.symm.trans ((matrix_linear_prop_of_mvpoly_poly_lem_16 _ c polynomialRingsDef_692 (fun a _ => he a ()) _).self_of_nhds.trans
        ((Finset.sum_apply μ _ _).symm.trans (congrFun h μ))))).le)
  obtain ⟨L, hL⟩ := (fderiv ℂ z p).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  obtain ⟨ρ', σ, t, d⟩ := convex_measure_eq_lem_6174 li (core_arithmetic_ne_zero_lem_158 (i := ρ) (x := fun w => L.toContinuousLinearMap (z w - z p))
    ((L.toContinuousLinearMap.analyticAt _).comp (hz.sub analyticAt_const)) (by simp) ((L.toContinuousLinearMap.hasFDerivAt.comp p
      (hz.differentiableAt.hasFDerivAt.sub_const _)).fderiv.trans (ContinuousLinearMap.ext (LinearMap.congr_fun hL))))
  refine ⟨ρ', σ, fun b => bind₁ (fun a => (LinearMap.toMatrix' L).toMvPolynomial a - C (L (z p) a)) (monomial (norm_ne_zero_of_deriv_inj_lem (t b)) 1),
    fun y => d (.trans (congrArg det (Matrix.ext fun ν μ => ?_)) y)⟩
  rw [of_apply, of_apply]
  beta_reduce
  rcases σ μ with a | b
  · rfl
  refine congrArg (abs_lt_lem_58 (submodule_eq_lem_354 s) (abs_sum_exists_of_deg_lem ν) · p) (funext fun w => .trans (congrArg (fun y => eval y (monomial (norm_ne_zero_of_deriv_inj_lem (t b)) 1))
    (funext fun a => ?_)) (eval₂Hom_bind₁ _ _ _ _).symm)
  refine .trans ?_ (map_sub (eval (z w)) _ _).symm
  rw [eval_C, toMvPolynomial_eval_eq_apply, LinearMap.toMatrix'_mulVec, map_sub]; rfl
end PureShimuraBounds.Z.ComplexAnalyticNs78
