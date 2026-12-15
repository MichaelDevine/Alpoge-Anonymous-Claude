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

namespace MatrixLinearNs2204

theorem norm_sum_exists_lem_4 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem matrix_linear_eventually_lem_38 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem matrix_linear_le_lem_548 {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : IsLogNormAbsEventuallyPred σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem matrix_linear_eq_lem_9992 {g : ℕ} {C C' : CoreArithmeticNs2430 ℂ g} (val_fld_2332 : C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16) (hE : C.PolynomialRingsNs34)
    (h_exp_le_hyp_114 : C'.PolynomialRingsNs34) (hc : ∀ j w : ℕ, C.c j w = C'.c j w) : C = C' := by
  have hf : C.f = C'.f := by
    funext j
    ext n
    by_cases hn : n + j < 0
    · have h1 := hE j (n + j) hn
      have h2 := h_exp_le_hyp_114 j (n + j) hn
      simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at h1 h2
      rw [h1, h2]
    · push_neg at hn
      have h := hc j (n + j).toNat
      rw [Int.toNat_of_nonneg hn] at h
      simpa only [CoreArithmeticNs2430.c, add_sub_cancel_right] using h
  cases C
  cases C'
  simp only [CoreArithmeticNs2430.mk.injEq]
  exact ⟨val_fld_2332, hf⟩

theorem matrix_linear_mem_of_norm_lem_12 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {n : ℕ} {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n}
    (hU : U.IsMatrixLinearEqPred1430) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.deg_ne_lem
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.core_arithmetic_eq_lem_244 (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_2340 n X U hU.1
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, absDef_164, -⟩ := hfin.2 _ h_eq_hyp_1204
  have := absDef_164
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.core_arithmetic_eq_lem_244 (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have zmodDef_48 : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.core_arithmetic_eq_lem_244 (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with h_step_hyp_50862
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [h_step_hyp_50862, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [h_step_hyp_50862, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using zmodDef_48 x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => witt_subspace_prop_of_mvpoly_poly_lem_138 y hy) hx hx'

theorem norm_exists_lem_146 {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} (hf : U.MatrixLinearNs1264 f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, h_mem_hyp_1056, huniq⟩ := hE
  choose M hM using hb
  choose ε hε h_le_hyp_3812 using fun i => norm_sum_exists_lem_4 (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have h_nonempty_hyp_44 : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' h_nonempty_hyp_44 with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have h_lt_hyp_462 : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have matrix_linear_mem_lem_1702 : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h_eq_hyp_2690 : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_step_hyp_47996 : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, polynomial_rings_eq_lem_496, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ h_lt_hyp_462 matrix_linear_mem_lem_1702) h)
      · exact Or.inr ⟨b, polynomial_rings_eq_lem_496, lt_of_lt_of_le hb matrix_linear_mem_lem_1702⟩
    obtain ⟨⟨i, s⟩, ⟨h_eq_hyp_5872, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨coreArithmeticDef_1336, hβ, -, hσ⟩ := h_mem_hyp_1056 i
    have hpx : U.p x 0 = convexMeasureDef_864 (β i) (e i) s := by rw [← hsx]; exact (hσ s h_eq_hyp_5872).2
    have hs0 : s ≠ 0 := h_eq_hyp_5872.1
    have hsr : ‖s‖ ^ e i < r := h_eq_hyp_5872.2
    have h_lt_hyp_1232 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases h_log_hyp_264 : β i with _ | matrix_linear_eq_lem_4104
      · rw [h_log_hyp_264] at hpx
        simp only [convexMeasureDef_864, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, polynomial_rings_eq_lem_496, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ h_lt_hyp_462 h_lt_hyp_1232).mp h
        · exfalso
          have h1 := (hroots b polynomial_rings_eq_lem_496).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr h_lt_hyp_1232).mpr hsr
          linarith
      · rw [h_log_hyp_264] at hpx
        simp only [convexMeasureDef_864, Option.elim] at hpx
        have h_eq_hyp_7048 := hβ matrix_linear_eq_lem_4104 h_log_hyp_264
        have hn : ‖U.p x 0 - matrix_linear_eq_lem_4104‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, polynomial_rings_eq_lem_496, hb⟩
        · exfalso
          have h1 := (hroots matrix_linear_eq_lem_4104 h_eq_hyp_7048).1
          have h2 := norm_sub_norm_le (U.p x 0) matrix_linear_eq_lem_4104
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ h_lt_hyp_462 matrix_linear_mem_lem_1702
          linarith
        · by_cases h_ne_zero_hyp_1932 : b = matrix_linear_eq_lem_4104
          · rw [← hn, ← h_ne_zero_hyp_1932]; exact hb
          · exfalso
            have h1 := (hroots matrix_linear_eq_lem_4104 h_eq_hyp_7048).2 b polynomial_rings_eq_lem_496 h_ne_zero_hyp_1932
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) matrix_linear_eq_lem_4104
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have h_norm_lt_hyp_12 : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le coreArithmeticDef_1336.ne').mp (lt_of_lt_of_le hst (h_eq_hyp_2690 i))
    have := h_le_hyp_3812 i s hs0 h_norm_lt_hyp_12
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, CoreArithmeticNs782, prop_fld_2190⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, h_log_abs_hyp_18⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, h_step_hyp_21172, artin_galois_exists_of_submodule_matrix_lem⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp artin_galois_exists_of_submodule_matrix_lem z hz⟩
      have := (mem_iInter₂.mp h_step_hyp_21172.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|CoreArithmeticNs782| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (h_step_hyp_47996 x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have h_step_hyp_14206 : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact h_log_abs_hyp_18 _ hmem
    have h_step_hyp_46254 : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have h_step_hyp_41780 : matrixNormSumDef (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [matrixNormSumDef, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h_step_hyp_14206 a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ CoreArithmeticNs782 * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := prop_fld_2190 x hx
      _ ≤ |CoreArithmeticNs782| * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |CoreArithmeticNs782| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end MatrixLinearNs2204

theorem MatrixLinearNs2204 : IsLinearRecurrenceEqPred32 := by
  unfold IsLinearRecurrenceEqPred32 IsCoreArithmeticMemPred46
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 matrixLinearDef_792 g X _ U C G ψ hV hN h_step_hyp_41426 x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_324 X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := matrixLinearDef_792 g X U C G ψ k β e σ r hV.1 hE hN
  obtain ⟨K, hK⟩ := h_step_hyp_41426
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine MatrixLinearNs2204.matrix_linear_le_lem_548 (K := K) ?_ (hi i).2.1
    obtain ⟨coreArithmeticDef_1336, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [MatrixLinearNs2204.matrix_linear_eventually_lem_38 coreArithmeticDef_1336 hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have core_arithmetic_eq_lem_15176 : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hconst : ∀ j w : ℕ, (C x).c j w = (C x').c j w := by
    intro j w
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := (hi i).2.2 j w
      refine ⟨M, ?_⟩
      filter_upwards [hM, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
      rw [core_arithmetic_eq_lem_15176 i, add_zero] at hs
      have h1 : 1 ≤ ‖s‖ ^ ((w : ℝ) * b i) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
          (mem_ball_zero_iff.mp hs1).le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
    obtain ⟨M, hM⟩ := MatrixLinearNs2204.norm_exists_lem_146 hE (hN.matrix_linear_prop_of_norm_lem_16 j w) supp_coeff_le_of_mvpoly_poly_lem_80
    exact MatrixLinearNs2204.matrix_linear_mem_of_norm_lem_12 witt_subspace_eq_of_mvpoly_poly_lem_350 hV (hN.matrix_linear_prop_of_norm_lem_16 j w).1 hM x hx x' hx'
  exact MatrixLinearNs2204.matrix_linear_eq_lem_9992 ((hN.fibre x).2.2.2.1.trans (hN.fibre x').2.2.2.1.symm)
    (hN.fibre x).2.1 (hN.fibre x').2.1 hconst

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
