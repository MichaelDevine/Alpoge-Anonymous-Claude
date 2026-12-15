import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)


namespace MatrixLinearNs1540

variable {Y : Type} [TopologicalSpace Y]

def up (Q : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) Q


lemma polynomial_rings_eq_of_mvpoly_poly_lem_460 (Q : MvPolynomial (Fin 1) ℂ) (ξ : Space2 1) :
    MvPolynomial.eval ξ Q = (up Q).eval (ξ 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [up]
  | add p q hp hq => rw [map_add, hp, hq]; simp [up]
  | mul_X p i hp =>
    simp only [up, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X] at *
    rw [hp, Subsingleton.elim i 0]


lemma convex_measure_ne_zero_lem_124 {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) : up Q ≠ 0 := by
  intro h0
  apply hQ
  apply MvPolynomial.funext
  intro ξ
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_460, h0]
  simp


lemma poly_eventually_lem {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ T in cofinite, P.eval T ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa using Polynomial.finite_setOfPred_isRoot hP


lemma convex_measure_ne_zero_of_mvpoly_poly_lem {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ T : ℂ, P.eval T ≠ 0 := by
  rw [ae_iff]
  have h1 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
  simpa [Polynomial.IsRoot] using h1


lemma mvpoly_poly_eventually_lem_20 {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ T in cofinite, MvPolynomial.eval (fun _ => T) Q ≠ 0 := by
  filter_upwards [poly_eventually_lem (convex_measure_ne_zero_lem_124 hQ)] with T hT
  rwa [polynomial_rings_eq_of_mvpoly_poly_lem_460]


omit [TopologicalSpace Y] in
lemma sum_mem_lem_2074 (F : MatrixLinearNs626 Y 1) (G : Y → ℝ≥0∞) :
    F.mass_2 G = ∫⁻ T : ℂ, ∑' y : F.abs_le_lem_6 (fun _ => T), G y := by
  have hp := (volume_preserving_funUnique (Fin 1) ℂ).symm
  have h1 := lintegral_map_equiv (μ := (volume : Measure ℂ))
    (fun ξ : Fin 1 → ℂ => ∑' y : F.abs_le_lem_6 ξ, G y) (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
  rw [hp.map_eq] at h1
  unfold MatrixLinearNs626.mass_2
  exact h1


lemma norm_eq_of_mvpoly_poly_lem_10 (F : MatrixLinearNs626 Y 1) (hF : F.IsMvpolyPolyAbsNeZeroPred2) {A : Subalgebra ℂ ℂ⸨X⸩} (φ b : A)
    (x : Y → A →ₐ[ℂ] ℂ) (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.abs_le_lem_6 T) (matrix_linear_nonempty_lem_12 φ (T 0)))
    (P : ℂ[X]) (hP : P ≠ 0) (G : Y → ℂ)
    (hG : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → G y = x y b / P.eval (F.p y 0)) :
    derivIntegralDef φ b P = F.mass_2 fun y => ‖G y‖ₑ ^ 2 := by
  have hΔ : ∀ᵐ T : ℂ, MvPolynomial.eval (fun _ => T) F.Δ ≠ 0 := by
    filter_upwards [convex_measure_ne_zero_of_mvpoly_poly_lem (convex_measure_ne_zero_lem_124 hF.1)] with T hT
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_460]
  rw [sum_mem_lem_2074]
  unfold derivIntegralDef
  refine lintegral_congr_ae ?_
  filter_upwards [hΔ, convex_measure_ne_zero_of_mvpoly_poly_lem hP] with T hT h_step_hyp_50318
  have hb := hx _ hT
  refine ((hb.equiv x).tsum_eq (fun w : matrix_linear_nonempty_lem_12 φ T => ‖w.1 b / P.eval T‖ₑ ^ 2)).symm.trans
    (tsum_congr fun y => ?_)
  have hy := y.2
  have hpy : F.p y 0 = T := congrFun (hy.2 : F.p y.1 = fun _ => T) 0
  rw [hG y.1 hy.1 (by rw [hpy]; exact h_step_hyp_50318), hpy]
  rfl


lemma polynomial_rings_iff_lem_322 {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : CoreArithmeticEchelonNs2 k y) : deriv_sum_eq_of_coeff_lem y ≠ 0 := by
  intro h0
  have h1 := LaurentSeries.derivative_iterate_coeff (R := ℂ) 1 y (-(k : ℤ) - 1)
  simp only [Function.iterate_one] at h1
  have h2 : deriv_sum_eq_of_coeff_lem y = LaurentSeries.derivative ℂ y := rfl
  rw [← h2, h0] at h1
  have h4 : -(k : ℤ) - 1 + ((1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  rw [h4, hy.1] at h1
  simp only [descPochhammer_one, Polynomial.smeval_X, HahnSeries.coeff_zero] at h1
  have hk' : (-(k : ℤ)) ≠ 0 := by omega
  have h3 : ((-(k : ℤ)) • (1 : ℂ)) ≠ 0 := by
    rw [zsmul_eq_mul, mul_one]; exact_mod_cast hk'
  apply h3
  convert h1.symm using 2
  simp


lemma artin_galois_lt_lem_2 {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : CoreArithmeticEchelonNs2 k y) : y.order < 0 := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h1
  omega

lemma matrix_linear_eq_lem_12930 {A : Subalgebra ℂ ℂ⸨X⸩} (w : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) :
    w (aeval φ q) = q.eval (w φ) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

lemma mvpoly_poly_tot_deg_exists_lem_14 {n : ℕ} (ξ : Space2 n) : 0 ≤ matrixNormSumDef ξ := by
  unfold matrixNormSumDef
  positivity

lemma artin_galois_exists_lem_222 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + matrixNormSumDef ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 := mvpoly_poly_tot_deg_exists_lem_14 ξ
  have h1 : 1 ≤ 1 + matrixNormSumDef ξ := le_add_of_nonneg_right h0
  have hi : ∀ i, ‖ξ i‖ ≤ 1 + matrixNormSumDef ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ matrixNormSumDef ξ := by
      unfold matrixNormSumDef
      exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ = ∏ i ∈ d.support, ‖ξ i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, (1 + matrixNormSumDef ξ) ^ d i := by
        gcongr with i
        exact hi i
    _ = (1 + matrixNormSumDef ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + matrixNormSumDef ξ) ^ Q.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

lemma matrix_linear_prop_of_mvpoly_poly_lem_362 {n : ℕ} (U : MatrixLinearNs626 Y n) (f : Y → ℂ) (E c : ℕ) (hf : U.ComplexAnalyticNs154 f)
    (hb : (fun y => MvPolynomial.eval (U.p y) U.Δ ^ E * f y) ∈ U.core_arithmetic_eq_lem_244 ((c : ℝ) • U.α)) :
    U.MatrixLinearNs1264 f := by
  obtain ⟨-, -, C0, val_fld_5594⟩ := hb
  obtain ⟨K, hK0, hK⟩ := artin_galois_exists_lem_222 U.Δ
  refine ⟨hf, E + c, K ^ c * (1 + max C0 0), fun y hy => ?_⟩
  have h_step_hyp_61424 := mvpoly_poly_tot_deg_exists_lem_14 (U.p y)
  have hX1 : 1 ≤ 1 + matrixNormSumDef (U.p y) := le_add_of_nonneg_right h_step_hyp_61424
  have matrix_linear_eq_lem_5150 : Real.exp (((c : ℝ) • U.α) y) = (1 + matrixNormSumDef (U.p y)) ^ c := by
    simp only [Pi.smul_apply, smul_eq_mul, MatrixLinearNs626.α]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h1 := val_fld_5594 y hy
  rw [matrix_linear_eq_lem_5150] at h1
  have h_card_eq_hyp_30 : 1 ≤ (1 + matrixNormSumDef (U.p y)) ^ c := one_le_pow₀ hX1
  have prop_fld_1538 := le_max_right C0 0
  have hM1 := le_max_left C0 0
  have ht : ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ ≤ (1 + max C0 0) * (1 + matrixNormSumDef (U.p y)) ^ c := by
    set t := ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖
    have matrix_linear_exists_lem_1318 : 0 ≤ t := norm_nonneg _
    by_cases h : t ≤ 1
    · nlinarith
    · have h' := not_le.mp h
      nlinarith
  have hD : ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c ≤
      K ^ c * (1 + matrixNormSumDef (U.p y)) ^ (U.Δ.totalDegree * c) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) c
  have h_exp_le_hyp_34 : U.Δ.totalDegree * c + c ≤ (E + c) * (U.Δ.totalDegree + 1) := by
    nlinarith [Nat.zero_le (E * U.Δ.totalDegree), Nat.zero_le E]
  calc ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ (E + c) * ‖f y‖
        = ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c * ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ := by
          rw [norm_mul, norm_pow]; ring
    _ ≤ (K ^ c * (1 + matrixNormSumDef (U.p y)) ^ (U.Δ.totalDegree * c)) *
          ((1 + max C0 0) * (1 + matrixNormSumDef (U.p y)) ^ c) :=
        mul_le_mul hD ht (norm_nonneg _) (by positivity)
    _ = K ^ c * (1 + max C0 0) * (1 + matrixNormSumDef (U.p y)) ^ (U.Δ.totalDegree * c + c) := by ring
    _ ≤ K ^ c * (1 + max C0 0) * (1 + matrixNormSumDef (U.p y)) ^ ((E + c) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 h_exp_le_hyp_34) (by positivity)

lemma matrix_linear_eq_lem_12052 (hl : CoreArithmeticNs134) {n : ℕ} (U : MatrixLinearNs626 Y n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (f : Y → ℂ)
    (hf : U.MatrixLinearNs1264 f) (j : ℕ) : U.MatrixLinearNs1264 fun y => f y ^ j := by
  have hm := hl.matrix_linear_prop_of_norm_lem_16 n Y U hU
  induction j with
  | zero => exact hm.2.2.1 _ _ (hm.1 1) (fun y _ => by simp)
  | succ j ih => exact hm.2.2.1 _ _ (hm.2.1 _ _ ih hf).2 (fun y _ => by simp [pow_succ])

lemma sum_eq_lem_1858 {n : ℕ} (U : MatrixLinearNs626 Y n) {ι : Type} [Fintype ι] (h : ι → Y → ℂ) (c : ι → ℂ)
    (hh : ∀ i, U.ComplexAnalyticNs154 (h i)) : U.ComplexAnalyticNs154 fun y => ∑ i, c i * h i y := by
  intro O σ hs
  have e : (fun y => ∑ i, c i * h i y) ∘ σ = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  exact DifferentiableOn.fun_sum (fun i _ => ((hh i) O σ hs).const_mul (c i))

lemma sum_mem_lem_936 (hl : CoreArithmeticNs134) {n : ℕ} (U : MatrixLinearNs626 Y n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : Y → ℂ)
    (hh : U.ComplexAnalyticNs154 h) : U.ComplexAnalyticNs154 fun y => ∑ᶠ y' ∈ U.abs_le_lem_6 (U.p y), h y' := by
  have hs := hl.deriv_sum_eq_of_analytic_lem n Y U hU
  intro O σ hσ
  obtain ⟨hO, -, h_mem_hyp_918⟩ := hσ
  intro h_step_hyp_62758 h_ne_zero_hyp_416
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO h_step_hyp_62758 h_ne_zero_hyp_416
  have hΔ : ∀ ξ ∈ ball h_step_hyp_62758 r, MvPolynomial.eval ξ U.Δ ≠ 0 := fun ξ hξ => by
    have h1 := hU.2.1 _ (h_mem_hyp_918 ξ (hball hξ)).1
    rwa [(h_mem_hyp_918 ξ (hball hξ)).2] at h1
  obtain ⟨τ, hτ, hbij⟩ := hs.2.2.1 (ball h_step_hyp_62758 r) isOpen_ball (convex_ball h_step_hyp_62758 r) hΔ
  have heq : EqOn (fun ξ => ∑ i, h (τ i ξ))
      ((fun y => ∑ᶠ y' ∈ U.abs_le_lem_6 (U.p y), h y') ∘ σ) (ball h_step_hyp_62758 r) := by
    intro ξ hξ
    simp only [Function.comp, (h_mem_hyp_918 ξ (hball hξ)).2]
    rw [← finsum_mem_eq_of_bijOn (fun i => τ i ξ) (hbij ξ hξ) (fun i _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hd : DifferentiableOn ℂ (fun ξ => ∑ i, h (τ i ξ)) (ball h_step_hyp_62758 r) :=
    DifferentiableOn.fun_sum fun i _ => hh _ _ (hτ i)
  exact ((hd.congr fun ξ hξ => (heq hξ).symm).differentiableAt
    (ball_mem_nhds h_step_hyp_62758 hr)).differentiableWithinAt

lemma sum_mem_lem_1546 (hl : CoreArithmeticNs134) {n : ℕ} (U : MatrixLinearNs626 Y n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : Y → ℂ)
    (hh : U.MatrixLinearNs1264 h) : U.MatrixLinearNs1264 fun y => ∑ᶠ y' ∈ U.abs_le_lem_6 (U.p y), h y' := by
  have hs := hl.deriv_sum_eq_of_analytic_lem n Y U hU
  obtain ⟨h_step_hyp_59684, a, C, hb⟩ := hh
  refine ⟨sum_mem_lem_936 hl U hU h h_step_hyp_59684, a, U.deg_ne_lem * max C 0, fun x hx => ?_⟩
  have hfin := hU.2.2.2 (U.p x)
  have hcard : hfin.toFinset.card = U.deg_ne_lem := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hs.2.1 _ (hU.2.1 x hx)
  set B := (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1))
  have hn : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := pow_nonneg (by linarith) _
  show _ * ‖∑ᶠ y' ∈ U.abs_le_lem_6 (U.p x), h y'‖ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖∑ y' ∈ hfin.toFinset, h y'‖
      ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ∑ y' ∈ hfin.toFinset, ‖h y'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ y' ∈ hfin.toFinset, ‖MvPolynomial.eval (U.p y') U.Δ‖ ^ a * ‖h y'‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(hfin.mem_toFinset.1 hy').2]
    _ ≤ ∑ y' ∈ hfin.toFinset, max C 0 * B := by
        refine Finset.sum_le_sum fun y' hy' => ?_
        have h_step_hyp_26576 := hfin.mem_toFinset.1 hy'
        have h1 := hb y' h_step_hyp_26576.1
        rw [h_step_hyp_26576.2] at h1 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    _ = U.deg_ne_lem * max C 0 * B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

lemma matrix_linear_mem_lem_2514 (hl : CoreArithmeticNs134) (F : MatrixLinearNs626 Y 1) (hF : F.IsMvpolyPolyAbsNeZeroPred2) (f g : Y → ℂ)
    (hf : F.ComplexAnalyticNs154 f) (hg : F.ComplexAnalyticNs154 g) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → f y = g y) : ∀ y ∈ F.Ω, f y = g y := by
  have hs := hl.deriv_sum_eq_of_analytic_lem 1 Y F hF
  intro y hy
  have hopen : IsOpen {ξ : Space2 1 | MvPolynomial.eval ξ F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (F.p y) (hF.2.1 y hy)
  obtain ⟨τ, hτ, hbij⟩ :=
    hs.2.2.1 (ball (F.p y) r) isOpen_ball (convex_ball _ r) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij (F.p y) (mem_ball_self hr)).surjOn
    (show y ∈ F.abs_le_lem_6 (F.p y) from ⟨hy, rfl⟩)
  have hcf : ContinuousOn (f ∘ τ i) (ball (F.p y) r) := (hf _ _ (hτ i)).continuousOn
  have hcg : ContinuousOn (g ∘ τ i) (ball (F.p y) r) := (hg _ _ (hτ i)).continuousOn
  let Z : Set (Space2 1) := (fun ζ : Space2 1 => ζ 0) ⁻¹' {T | P.IsRoot T}
  have IsConvexMeasureExistsPred82 : Z.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).preimage fun a _ b _ hab => ?_
    funext j
    rw [Subsingleton.elim j 0]
    exact hab
  have h_zmod_eq_hyp_14 : EqOn (f ∘ τ i) (g ∘ τ i) (ball (F.p y) r ∩ Zᶜ) := fun ζ hζ => by
    have h1 := (hτ i).2.2 ζ hζ.1
    simp only [Function.comp]
    refine h _ h1.1 ?_
    rw [h1.2]
    exact hζ.2
  have hsub : ball (F.p y) r ⊆ closure (ball (F.p y) r ∩ Zᶜ) :=
    (IsConvexMeasureExistsPred82.countable.dense_compl ℂ).open_subset_closure_inter isOpen_ball
  have h2 := h_zmod_eq_hyp_14.of_subset_closure hcf hcg inter_subset_left hsub (mem_ball_self hr)
  simpa [Function.comp, hi] using h2

lemma nat_deg_ne_zero_of_coeff_lem (hl : CoreArithmeticNs134) {n : ℕ} (U : MatrixLinearNs626 Y n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (IsPolyCoeffNatDegLePred6 : 0 < U.deg_ne_lem)
    (t : Space2 n → ℂ) (ht : U.MatrixLinearNs1264 fun y => t (U.p y)) :
    ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      MvPolynomial.eval ξ U.Δ ^ a * t ξ = MvPolynomial.eval ξ R := by
  obtain ⟨a, P, hP⟩ := (hl.matrix_linear_prop_of_norm_lem_16 n Y U hU).2.2.2.1 _ ht
  have hcard := (hl.deriv_sum_eq_of_analytic_lem n Y U hU).2.1
  refine ⟨a, MvPolynomial.C (-((U.deg_ne_lem : ℂ)⁻¹)) * P.coeff (U.deg_ne_lem - 1), fun ξ hξ => ?_⟩
  set w := MvPolynomial.eval ξ U.Δ ^ a * t ξ
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = (s - w) ^ U.deg_ne_lem := by
    intro s
    rw [hP ξ hξ s, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    have h1 : ∀ y ∈ (hU.2.2.2 ξ).toFinset,
        s - MvPolynomial.eval ξ U.Δ ^ a * t (U.p y) = s - w := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hy.2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, ← hcard ξ hξ,
      Set.ncard_eq_toFinset_card _ (hU.2.2.2 ξ)]
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : P.map (MvPolynomial.eval ξ) = (X + C (-w)) ^ U.deg_ne_lem := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, mvpoly_poly_tot_deg_le_lem_206, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have matrix_linear_eq_lem_10524 := congrArg (fun q : ℂ[X] => q.coeff (U.deg_ne_lem - 1)) matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_add_C_pow] at matrix_linear_eq_lem_10524
  have hm : U.deg_ne_lem - (U.deg_ne_lem - 1) = 1 := by omega
  rw [hm, pow_one, Nat.choose_symm_of_eq_add (show U.deg_ne_lem = (U.deg_ne_lem - 1) + 1 by omega),
    Nat.choose_one_right] at matrix_linear_eq_lem_10524
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, matrix_linear_eq_lem_10524]
  have hd : (U.deg_ne_lem : ℂ) ≠ 0 := Nat.cast_ne_zero.2 IsPolyCoeffNatDegLePred6.ne'
  field_simp

lemma mvpoly_poly_exists_lem_38 {n : ℕ} {ι : Type} [Finite ι] (Δ : MvPolynomial (Fin n) ℂ) (t : ι → Space2 n → ℂ)
    (h : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ R) :
    ∃ (a : ℕ) (R : ι → MvPolynomial (Fin n) ℂ), ∀ i ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ (R i) := by
  choose a R hR using h
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup a, fun i => Δ ^ (Finset.univ.sup a - a i) * R i, fun i ξ hξ => ?_⟩
  have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, ← hR i ξ hξ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

lemma matrix_det_eq_lem_18 {m : ℕ} (v w : Fin m → ℂ) (c : ℂ) :
    (Matrix.vandermonde v).mulVec
      ((c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).adjugate.mulVec
        (c • (Matrix.vandermonde v).transpose.mulVec w)) =
      (c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).det • w := by
  set V := Matrix.vandermonde v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  have key : V * (c • (V.transpose * V)).adjugate * (c • V.transpose) =
      (c • (V.transpose * V)).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
      Fintype.card_fin]
    have hc : c ^ (m - 1) * c = c ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc V * (c ^ (m - 1) • (V.adjugate * V.transpose.adjugate)) * (c • V.transpose)
        = (c ^ (m - 1) * c) • ((V * V.adjugate) * (V.transpose.adjugate * V.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm c]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hc, smul_mul_smul_comm, Matrix.one_mul,
            smul_smul, Matrix.det_transpose]
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma submoduleDef_200 (hl : CoreArithmeticNs134) (F : MatrixLinearNs626 Y 1) (hF : F.IsMvpolyPolyAbsNeZeroPred2) (IsPolyCoeffNatDegLePred6 : 0 < F.deg_ne_lem) (u f : Y → ℂ)
    (hu : F.MatrixLinearNs1264 u) (hf : F.MatrixLinearNs1264 f) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (N : ℕ → MvPolynomial (Fin 1) ℂ),
      (∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → InjOn u (F.abs_le_lem_6 ξ) → MvPolynomial.eval ξ P ≠ 0) ∧
      ∀ y ∈ F.Ω, f y * MvPolynomial.eval (F.p y) P =
        ∑ j ∈ Finset.range F.deg_ne_lem, MvPolynomial.eval (F.p y) (N j) * u y ^ j := by
  have hML := hl.matrix_linear_prop_of_norm_lem_16 1 Y F hF
  have h_exists_hyp_148 := hl.deriv_sum_eq_of_analytic_lem 1 Y F hF
  let t : (Fin F.deg_ne_lem × Fin F.deg_ne_lem) ⊕ Fin F.deg_ne_lem → Space2 1 → ℂ := Sum.elim
    (fun mvpolyPolyAbsDef_78 ξ => ∑ᶠ y ∈ F.abs_le_lem_6 ξ, u y ^ ((mvpolyPolyAbsDef_78.1 : ℕ) + mvpolyPolyAbsDef_78.2))
    (fun j ξ => ∑ᶠ y ∈ F.abs_le_lem_6 ξ, f y * u y ^ (j : ℕ))
  have ht : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin 1) ℂ), ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 →
      MvPolynomial.eval ξ F.Δ ^ a * t i ξ = MvPolynomial.eval ξ R := by
    intro i
    apply nat_deg_ne_zero_of_coeff_lem hl F hF IsPolyCoeffNatDegLePred6
    rcases i with mvpolyPolyAbsDef_78 | j
    · exact sum_mem_lem_1546 hl F hF _ (matrix_linear_eq_lem_12052 hl F hF u hu _)
    · exact sum_mem_lem_1546 hl F hF _ ((hML.2.1 f _ hf (matrix_linear_eq_lem_12052 hl F hF u hu _)).2)
  obtain ⟨a, R, hR⟩ := mvpoly_poly_exists_lem_38 F.Δ t ht
  let CoreArithmeticNs918 : Matrix (Fin F.deg_ne_lem) (Fin F.deg_ne_lem) (MvPolynomial (Fin 1) ℂ) :=
    Matrix.of fun i j => R (Sum.inl (i, j))
  let IsMatrixDetNeZeroPred8 : Fin F.deg_ne_lem → MvPolynomial (Fin 1) ℂ := fun j => R (Sum.inr j)
  have enum : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∃ e : Fin F.deg_ne_lem → Y, BijOn e univ (F.abs_le_lem_6 ξ) := by
    intro ξ hξ
    have hopen : IsOpen {ζ : Space2 1 | MvPolynomial.eval ζ F.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
    obtain ⟨σ, -, hσ⟩ := h_exists_hyp_148.2.2.1 (Metric.ball ξ r) Metric.isOpen_ball (convex_ball ξ r)
      (fun ζ hζ => hball hζ)
    exact ⟨fun i => σ i ξ, hσ ξ (Metric.mem_ball_self hr)⟩
  have hsum : ∀ ξ (e : Fin F.deg_ne_lem → Y), BijOn e univ (F.abs_le_lem_6 ξ) → ∀ g : Y → ℂ,
      ∑ᶠ y ∈ F.abs_le_lem_6 ξ, g y = ∑ l, g (e l) := by
    intro ξ e he g
    rw [← finsum_mem_eq_of_bijOn e he (fun _ _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have h_eq_hyp_8270 : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∀ e : Fin F.deg_ne_lem → Y, BijOn e univ (F.abs_le_lem_6 ξ) →
      CoreArithmeticNs918.map (MvPolynomial.eval ξ) = (MvPolynomial.eval ξ F.Δ ^ a) •
        ((Matrix.vandermonde fun l => u (e l)).transpose * Matrix.vandermonde fun l => u (e l)) ∧
      (fun j => MvPolynomial.eval ξ (IsMatrixDetNeZeroPred8 j)) = (MvPolynomial.eval ξ F.Δ ^ a) •
        (Matrix.vandermonde fun l => u (e l)).transpose.mulVec fun l => f (e l) := by
    intro ξ hξ e he
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, CoreArithmeticNs918, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inl, hsum ξ e he, pow_add]
    · ext j
      simp only [IsMatrixDetNeZeroPred8, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inr, hsum ξ e he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨CoreArithmeticNs918.det, fun j => if hj : j < F.deg_ne_lem then (CoreArithmeticNs918.adjugate.mulVec IsMatrixDetNeZeroPred8) ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro ξ hξ hinj
    obtain ⟨e, he⟩ := enum ξ hξ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (h_eq_hyp_8270 ξ hξ e he).1, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_transpose]
    have core_arithmetic_eq_lem_15176 : Function.Injective fun l => u (e l) := fun l1 sqrtNormIntegralDef h12 =>
      he.injOn (mem_univ _) (mem_univ _)
        (hinj (he.mapsTo (mem_univ _)) (he.mapsTo (mem_univ _)) h12)
    have hV := (Matrix.det_vandermonde_ne_zero_iff).2 core_arithmetic_eq_lem_15176
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hξ)) (mul_ne_zero hV hV)
  · intro y hy
    have hξ := hF.2.1 y hy
    obtain ⟨e, he⟩ := enum _ hξ
    obtain ⟨l, -, hl⟩ := he.surjOn (show y ∈ F.abs_le_lem_6 (F.p y) from ⟨hy, rfl⟩)
    obtain ⟨h1, h2⟩ := h_eq_hyp_8270 _ hξ e he
    have hs := congrFun (matrix_det_eq_lem_18 (fun l => u (e l)) (fun l => f (e l))
      (MvPolynomial.eval (F.p y) F.Δ ^ a)) l
    rw [← h1, ← h2] at hs
    have hN : ∀ j, MvPolynomial.eval (F.p y) ((CoreArithmeticNs918.adjugate.mulVec IsMatrixDetNeZeroPred8) j) =
        ((CoreArithmeticNs918.map (MvPolynomial.eval (F.p y))).adjugate.mulVec
          fun j => MvPolynomial.eval (F.p y) (IsMatrixDetNeZeroPred8 j)) j := by
      intro j
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply (MvPolynomial.eval (F.p y)) CoreArithmeticNs918.adjugate,
        RingHom.map_adjugate]
      rfl
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, Fin.eta, hN]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, hl] at hs
    rw [mul_comm, ← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma deriv_eq_lem_10 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  show (HahnSeries.ofPowerSeries ℤ ℂ) (algebraMap ℂ (PowerSeries ℂ) c) = _
  simp [HahnSeries.ofPowerSeries_C]

lemma sum_eq_lem_2322 {g : ℕ} (C : CoreArithmeticNs2430 ℂ g) (φ : C.ring) (a : Fin g → C.ring) (D : ℂ[X])
    (ha : ∀ i, MatrixLinearCommNs φ (a i) D (IsConvexMeasureLePred C i)) (c : Fin g → ℂ) :
    ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * deriv_sum_eq_of_coeff_lem φ.1 = (aeval φ D).1 * ∑ i, c i • IsConvexMeasureLePred C i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, deriv_eq_lem_10]
  ring

lemma matrix_exists_of_lin_indep_lem (hl : CoreArithmeticNs134) (he : IsMvpolyPolyDegLtPred4) (hfl : IsContMatrixAbsExistsPred2) (hfe : IsLinearRecurrenceIffPred10) {g k : ℕ}
    (C : CoreArithmeticNs2430 ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) (F : MatrixLinearNs626 Y 1)
    (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ) (hV : C.CoreArithmeticModelNs) (h_le_hyp_2146 : IsIntegrallyClosed C.ring)
    (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1)
    (ha : ∀ i, MatrixLinearCommNs φ (a i) D (IsConvexMeasureLePred C i)) (hF : F.IsMvpolyPolyAbsNeZeroPred2)
    (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.abs_le_lem_6 T) (matrix_linear_nonempty_lem_12 φ (T 0)))
    (absDef_164 : F.MatrixLinearNs1264 fun y => x y f)
    (hh : ∀ i, F.ComplexAnalyticNs154 (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0))
    (u : Y → ℂ) (hu : u ∈ F.matrix_linear_eventually_lem_2 0) : ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, u y = ∑ i, c i * h i y := by
  rcases F.Ω.eq_empty_or_nonempty with h_step_hyp_61992 | ⟨sumDef_200, hy0⟩
  · exact ⟨0, fun y hy => by simp [h_step_hyp_61992] at hy⟩
  have h_exists_hyp_148 := hl.deriv_sum_eq_of_analytic_lem 1 Y F hF
  have hxφ : ∀ y ∈ F.Ω, x y φ = F.p y 0 := fun y hy =>
    (hx _ (hF.2.1 y hy)).mapsTo (show y ∈ F.abs_le_lem_6 (F.p y) from ⟨hy, rfl⟩)
  have hcard : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → (F.abs_le_lem_6 T).ncard = F.deg_ne_lem := h_exists_hyp_148.2.1
  have IsPolyCoeffNatDegLePred6 : 0 < F.deg_ne_lem := by
    rw [← hcard _ (hF.2.1 sumDef_200 hy0)]
    exact (Set.ncard_pos (hF.2.2.2 _)).2 ⟨sumDef_200, hy0, rfl⟩
  obtain ⟨E, c0, h_eq_hyp_998⟩ := hl.pointwise 1 Y F (Fin 0) Fin.elim0 hF (fun i => Fin.elim0 i)
  have hb := h_eq_hyp_998 0 (Submodule.zero_mem _) u hu
  rw [zero_add] at hb
  have h_step_hyp_28730 : F.MatrixLinearNs1264 u := matrix_linear_prop_of_mvpoly_poly_lem_362 F u E c0 hu.1 hb
  obtain ⟨P, N, h_ne_hyp_196, hPN⟩ := submoduleDef_200 hl F hF IsPolyCoeffNatDegLePred6 (fun y => x y f) u absDef_164 h_step_hyp_28730
  have val_fld_2332 : CoreArithmeticEchelonNs C.ring g := he.val_fld_2382.1 g C hV
  obtain ⟨-, ⟨cc, hcc, -⟩, -, hsep⟩ := he.val_fld_3280 C.ring g k φ f val_fld_2332 hk hφ hf
  have h_le_hyp_9210 := (hsep 0 (cc, Fin.elim0) hcc).1
  obtain ⟨MatrixLinearNs2180, h_eq_hyp_1492, h_step_hyp_50874⟩ := (h_le_hyp_9210.and (mvpoly_poly_eventually_lem_20 hF.1)).exists
  have hinj : InjOn (fun y => x y f) (F.abs_le_lem_6 (fun _ => MatrixLinearNs2180)) := by
    intro core_arithmetic_le_lem_1694 hy1 y2 hy2 h12
    have polynomial_rings_eq_lem_496 := hx _ h_step_hyp_50874
    exact polynomial_rings_eq_lem_496.injOn hy1 hy2 (((hsep 0 (cc, Fin.elim0) hcc).2 MatrixLinearNs2180).2.2 h_eq_hyp_1492 |>.injOn
      (polynomial_rings_eq_lem_496.mapsTo hy1) (polynomial_rings_eq_lem_496.mapsTo hy2) h12)
  have h_mvpoly_poly_hyp_68 : MvPolynomial.eval (fun _ => MatrixLinearNs2180) P ≠ 0 := h_ne_hyp_196 _ h_step_hyp_50874 hinj
  have h_ne_zero_hyp_1996 : (up P).eval MatrixLinearNs2180 ≠ 0 := by rwa [polynomial_rings_eq_of_mvpoly_poly_lem_460] at h_mvpoly_poly_hyp_68
  have h_eq_hyp_4996 : up P ≠ 0 := fun h0 => h_ne_zero_hyp_1996 (by simp [h0])
  let b : C.ring := ∑ j ∈ Finset.range F.deg_ne_lem, aeval φ (up (N j)) * f ^ j
  have hxb : ∀ y ∈ F.Ω, x y b = u y * (up P).eval (F.p y 0) := by
    intro y hy
    simp only [b, map_sum, map_mul, map_pow, matrix_linear_eq_lem_12930, hxφ y hy, ← polynomial_rings_eq_of_mvpoly_poly_lem_460]
    exact (hPN y hy).symm
  obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ : (F.abs_le_lem_6 (fun _ => MatrixLinearNs2180)).Nonempty := by
    rw [← Set.ncard_pos (hF.2.2.2 _), hcard _ h_step_hyp_50874]; exact IsPolyCoeffNatDegLePred6
  have hxP : x core_arithmetic_le_lem_1694 (aeval φ (up P)) = (up P).eval MatrixLinearNs2180 := by
    rw [matrix_linear_eq_lem_12930, hxφ core_arithmetic_le_lem_1694 hy1.1, hy1.2]
  have coeff_ne_zero_of_val_lem : (aeval φ (up P)).1 ≠ 0 := by
    intro h0
    have h1 : aeval φ (up P) = 0 := Subtype.ext h0
    rw [h1, map_zero] at hxP
    exact h_ne_zero_hyp_1996 hxP.symm
  obtain ⟨ω, h_step_hyp_59272⟩ : ∃ ω : ℂ⸨X⸩, ω = b.1 * deriv_sum_eq_of_coeff_lem φ.1 / (aeval φ (up P)).1 := ⟨_, rfl⟩
  have hrep : MatrixLinearCommNs φ b (up P) ω := ⟨h_eq_hyp_4996, by rw [h_step_hyp_59272]; field_simp⟩
  have abs_exists_lem_488 : derivIntegralDef φ b (up P) < ⊤ := by
    rw [norm_eq_of_mvpoly_poly_lem_10 F hF φ b x hx (up P) h_eq_hyp_4996 u (fun y hy hp => by
      rw [hxb y hy, mul_div_cancel_right₀ _ hp])]
    have h2 := hu.2.2
    simpa using h2
  have hω : ω ∈ forms C.ring := (hfe C.ring g k φ f b (up P) ω val_fld_2332 hk hφ hf h_le_hyp_2146 hrep).1 abs_exists_lem_488
  have h_eq_hyp_3952 := ((hfl g C hV).2.1 ω).1 hω
  let c : Fin g → ℂ := fun i => ω.coeff (nat_deg_exists_lem_2 C i - 1 : ℤ)
  have h_step_hyp_32466 : b.1 * deriv_sum_eq_of_coeff_lem φ.1 = (aeval φ (up P)).1 * ∑ i, c i • IsConvexMeasureLePred C i := by
    rw [hrep.2, ← h_eq_hyp_3952]
  have hd := polynomial_rings_iff_lem_322 hk φ.1 hφ
  refine ⟨c, ?_⟩
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    have polynomial_rings_eq_lem_496 : b = 0 := by
      apply Subtype.ext
      have h3 : b.1 * deriv_sum_eq_of_coeff_lem φ.1 = 0 := by rw [h_step_hyp_32466]; simp
      exact (mul_eq_zero.1 h3).resolve_right hd
    refine matrix_linear_mem_lem_2514 hl F hF u _ hu.1 (sum_eq_lem_1858 F h c fun i => (hh i).1) (up P) h_eq_hyp_4996 ?_
    intro y hy hp
    have h4 := hxb y hy
    rw [polynomial_rings_eq_lem_496, map_zero] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_eq_zero.1 h4.symm).resolve_right hp
  have h_eq_hyp_322 : aeval φ D * b = aeval φ (up P) * ∑ i, c i • a i := by
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    have e2 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * deriv_sum_eq_of_coeff_lem φ.1 =
        (aeval φ D).1 * ∑ i, c i • IsConvexMeasureLePred C i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, deriv_eq_lem_10]
      ring
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, h_step_hyp_32466, mul_assoc (aeval φ (up P)).1, e2]
    ring
  refine matrix_linear_mem_lem_2514 hl F hF u _ hu.1 (sum_eq_lem_1858 F h c fun i => (hh i).1) (up P * D)
    (mul_ne_zero h_eq_hyp_4996 hD) ?_
  intro y hy hp
  rw [Polynomial.eval_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have h5 := congrArg (x y) h_eq_hyp_322
  simp only [map_mul, map_sum, map_smul, smul_eq_mul, hxb y hy, matrix_linear_eq_lem_12930, hxφ y hy] at h5
  simp only [(hh _).2 y hy, mul_div_assoc']
  rw [← Finset.sum_div, eq_div_iff hp2]
  apply mul_left_cancel₀ hp1
  linear_combination h5

end MatrixLinearNs1540

theorem MatrixLinearNs1540 : IsLinearRecurrenceEqPred42 := by
  intro hl he hfl hfe g k C φ f a D H Y _ F x h hV h_le_hyp_2146 hk hφ hf ha hH hF hx absDef_164 hh
  refine ⟨hH.1, fun i => (hh i).1, MatrixLinearNs1540.matrix_exists_of_lin_indep_lem hl he hfl hfe C φ f a D F x h hV h_le_hyp_2146
    hk hφ hf ha hF hx absDef_164 hh, ?_⟩
  intro c
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    simp [MatrixLinearNs626.mass_2]
  have hrep : MatrixLinearCommNs φ (∑ i, c i • a i) D (∑ i, c i • IsConvexMeasureLePred C i) :=
    ⟨hD, MatrixLinearNs1540.sum_eq_lem_2322 C φ a D ha c⟩
  rw [← hH.2 c φ (∑ i, c i • a i) D (MatrixLinearNs1540.artin_galois_lt_lem_2 hk _ hφ) hrep]
  symm
  refine MatrixLinearNs1540.norm_eq_of_mvpoly_poly_lem_10 F hF φ _ x hx D hrep.1 _ fun y hy _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, (hh _).2 y hy, Finset.sum_div, mul_div_assoc]

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
