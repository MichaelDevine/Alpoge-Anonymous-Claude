import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs2164NormEq374
import Proofs.PolynomialRings.PolynomialRingsNs150ConvexMeasureEq
import Proofs.PolynomialRings.PolynomialRingsNs428NormSumLe
import Proofs.ConvexMeasure.ConvexMeasureNs882ContEqAbs
import Proofs.ConvexMeasure.ConvexMeasureNs734IntegrableEqCont

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs1092
open Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.ConvexMeasureNs1092

namespace Arithmetic2.Hyperbolic.Log2

variable {N n : ℕ}

private theorem norm_sum_le_lem_132 {P : ℕ} (u v : Space2 P) : ‖u ⬝ᵥ v‖ ≤ P * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖u i * v i‖ ≤ ∑ _i : Fin P, ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = P * (‖u‖ * ‖v‖) := by simp

private theorem lin_indep_prop_of_norm_lem {m P : ℕ} (l w v : Fin m → Space2 P) (A ε : ℝ)
    (hl : ∀ a, ‖l a‖ ≤ A) (h_sum_hyp_218 : ∀ a b, l a ⬝ᵥ w b = if a = b then 1 else 0)
    (core_arithmetic_eq_lem_15176 : ∀ b, ‖w b - v b‖ ≤ ε) (hA : 0 ≤ A) (h_step_hyp_47216 : m * (P * (A * ε)) ≤ 1 / 2) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h_eq_hyp_322 : ∀ a, g a = ∑ b, g b * (l a ⬝ᵥ (w b - v b)) := by
    intro a
    have h1 : l a ⬝ᵥ (∑ b, g b • v b) = 0 := by rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at h1
    simp only [dotProduct_smul, smul_eq_mul] at h1
    simp only [dotProduct_sub, mul_sub, Finset.sum_sub_distrib, h1, sub_zero, h_sum_hyp_218]
    simp
  have hb : ∀ a, ‖g a‖ ≤ ‖g‖ / 2 := by
    intro a
    rw [h_eq_hyp_322 a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b, ‖g b * (l a ⬝ᵥ (w b - v b))‖ ≤ ∑ _b : Fin m, ‖g‖ * (P * (A * ε)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          refine mul_le_mul (norm_le_pi_norm g b) ?_ (norm_nonneg _) (norm_nonneg _)
          refine (norm_sum_le_lem_132 _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hl a) (core_arithmetic_eq_lem_15176 b) (norm_nonneg _) hA) (Nat.cast_nonneg _)
      _ = ‖g‖ * (m * (P * (A * ε))) := by simp; ring
      _ ≤ ‖g‖ * (1 / 2) := mul_le_mul_of_nonneg_left h_step_hyp_47216 (norm_nonneg _)
      _ = ‖g‖ / 2 := by ring
  have hg0 : ‖g‖ ≤ ‖g‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 hb
  have h_ne_zero_hyp_186 : ‖g‖ = 0 := le_antisymm (by linarith [norm_nonneg g]) (norm_nonneg g)
  intro a
  have := norm_le_pi_norm g a
  rw [h_ne_zero_hyp_186] at this
  exact norm_le_zero_iff.1 this

private theorem polynomial_rings_eq_of_cont_lem_6 (C : Pair N n) :
    Continuous (fun p : Space2 N × (Fin n → Space2 C.R) => C.mvpolyPolyCoeffDef p.1 p.2) := by
  refine continuous_pi fun b => ?_
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_zero]
    exact continuous_pi fun a => (MvPolynomial.continuous_eval _).comp continuous_fst
  · simp only [Pair.mvpolyPolyCoeffDef, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [schemes_curves_prop_lem_8]
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous fun a : Space2 N × (Fin n → Space2 C.R) => a.2 j i := by fun_prop
    exact h1.mul ((MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst)

private theorem convex_measure_exists_lem_178 (C : Pair N n) (ρ T : ℝ) (hρ : 0 < ρ) :
    ∃ s₁ > 0, s₁ ≤ ρ ∧ ∀ (X : ℂ → Space2 N) c L (V : ℂ → Space2 N) Y, C.IsMatrixLinearMemPred36 T X c L → IsAnalyticDerivNormLePred T V →
      C.ComplexAnalyticStruct8 ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₁, ∀ z ∈ closedBall (0 : ℂ) 1, C.LinearRecurrenceNs4 (Y t z) (c z) := by
  set T₁ : ℝ := max T 1 with hT₁
  have h_le_hyp_5366 : 1 ≤ T₁ := le_max_right _ _
  have h_lt_hyp_1774 : 0 < T₁ := by linarith
  have h_le_hyp_3586 : T ≤ T₁ := le_max_left _ _
  set ε : ℝ := 1 / (2 * (((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁))) with hε
  have h_lt_hyp_2054 : 0 < ε := by positivity
  have h_step_hyp_47216 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ 1 / 2 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * ((C.P : ℝ) * (T₁ * ε)) ≤ ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε := by
      push_cast
      have : (C.P : ℝ) * (T₁ * ε) ≤ ((C.P : ℝ) + 1) * T₁ * ε := by nlinarith
      nlinarith
    have h2 : ((n : ℝ) + 1) * (((C.P : ℝ) + 1) * T₁) * ε = 1 / 2 := by
      rw [hε]; field_simp
    linarith
  set S := closedBall (0 : Space2 N × (Fin n → Space2 C.R)) (T₁ + 1) with hS
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous (polynomial_rings_eq_of_cont_lem_6 C).continuousOn) ε h_lt_hyp_2054
  set s₁ : ℝ := min (min ρ 1) (min δ₁ 1 / (3 * T₁)) with hs₁
  have h_lt_hyp_1862 : 0 < s₁ := lt_min (lt_min hρ one_pos) (by positivity)
  refine ⟨s₁, h_lt_hyp_1862, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  intro X c L V Y hX hV hY t ht z hz
  have ht' : ‖t‖ < s₁ := by simpa using ht
  have h_norm_lt_hyp_54 : ‖t‖ < ρ := ht'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have core_arithmetic_eq_lem_1284 : ‖t‖ < 1 := ht'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h_norm_lt_hyp_96 : 3 * T₁ * ‖t‖ < min δ₁ 1 := by
    have h := ht'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have val_prod_le_lem_4 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; exact h_norm_lt_hyp_54
  obtain ⟨h_mem_hyp_928, W, R, hW, hR⟩ := hY
  obtain ⟨h_eq_hyp_2992, h_tendsto_hyp_104, -⟩ := hR t val_prod_le_lem_4
  have h_eq_hyp_8498 : ‖X z‖ ≤ T₁ := (hX.2.1.2.1 z hz).trans h_le_hyp_3586
  have hcz : ‖c z‖ ≤ T₁ := (hX.2.2.1.2.1 z hz).trans h_le_hyp_3586
  have h_norm_le_hyp_4 : ‖V z‖ ≤ T₁ := (hV.2.1 z hz).trans h_le_hyp_3586
  have h_step_hyp_59616 : ‖W z‖ ≤ T₁ := (hW.2.1 z hz).trans h_le_hyp_3586
  have h_norm_le_hyp_36 : ‖R t z‖ ≤ T₁ := (h_eq_hyp_2992.2.1 z hz).trans h_le_hyp_3586
  have hdiff : ‖Y t z - X z‖ ≤ 3 * T₁ * ‖t‖ := by
    rw [h_tendsto_hyp_104 z hz]
    have heq : X z + t • V z + t ^ 2 • W z + t ^ 3 • R t z - X z = t • V z + t ^ 2 • W z + t ^ 3 • R t z := by
      abel
    rw [heq]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    have h2 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    have h3 : ‖t‖ ^ 3 ≤ ‖t‖ := by nlinarith
    calc ‖t • V z + t ^ 2 • W z + t ^ 3 • R t z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * T₁ + ‖t‖ ^ 3 * T₁ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [norm_smul]; exact mul_le_mul_of_nonneg_left h_norm_le_hyp_4 h0
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_step_hyp_59616 (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left h_norm_le_hyp_36 (by positivity)
      _ ≤ 3 * T₁ * ‖t‖ := by nlinarith
  have core_arithmetic_eq_lem_3242 : ‖Y t z - X z‖ < δ₁ := by linarith [min_le_left δ₁ 1]
  have has_deriv_eq_lem_62 : ‖Y t z - X z‖ < 1 := by linarith [min_le_right δ₁ 1]
  have h_mem_hyp_4174 : (X z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) (by linarith)
  have h_mem_hyp_1052 : (Y t z, c z) ∈ S := by
    rw [hS, mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ (by linarith)
    have := norm_le_insert' (Y t z) (X z)
    linarith
  have hdist : dist (X z, c z) (Y t z, c z) < δ₁ := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, norm_sub_rev]
    exact max_lt core_arithmetic_eq_lem_3242 hδ₁
  have h_eq_hyp_3334 := hU _ h_mem_hyp_4174 _ h_mem_hyp_1052 hdist
  rw [dist_eq_norm] at h_eq_hyp_3334
  refine ⟨(h_mem_hyp_928 t val_prod_le_lem_4 z hz).2, ?_⟩
  refine lin_indep_prop_of_norm_lem (L z) (C.mvpolyPolyCoeffDef (X z) (c z)) (C.mvpolyPolyCoeffDef (Y t z) (c z)) T₁ ε
    (fun a => (norm_le_pi_norm (L z) a).trans ((hX.2.2.2.2.1 z hz).trans h_le_hyp_3586)) (hX.1 z hz).2
    (fun b => ?_) h_lt_hyp_1774.le h_step_hyp_47216
  have := norm_le_pi_norm (C.mvpolyPolyCoeffDef (X z) (c z) - C.mvpolyPolyCoeffDef (Y t z) (c z)) b
  rw [Pi.sub_apply] at this
  exact this.trans h_eq_hyp_3334.le

private theorem convex_measure_eq_lem_4376 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (y V : Space2 N) (r : ℝ) :
    C.sum_eq_lem_32 δ φ y (r • V) = r ^ 2 * C.sum_eq_lem_32 δ φ y V := by
  unfold MatrixLinearClassesNs.sum_eq_lem_32
  rw [PolynomialRingsNs150.convex_measure_eq_of_matrix_lem_48, PolynomialRingsNs150.polynomial_rings_eq_lem_3018, PolynomialRingsNs150.convex_measure_eq_lem_1946]
  ring

theorem convex_measure_eq_lem_7306 : ConvexMeasureNs1092 := by
  intro hG h_eq_hyp_9156 val_fld_4704 prop_fld_480 N n C δ φ ρ T hφ hρ η hη
  obtain ⟨ρ₁, h_le_hyp_12318, h_step_hyp_42472, artin_galois_eq_lem_1764⟩ := convex_measure_exists_lem_178 C.toPair ρ T hρ
  obtain ⟨s₀, hs₀, sumDef_264⟩ := PolynomialRingsNs428.deriv_exists_lem_22 prop_fld_480 C δ φ ρ T hφ hρ η hη
  have h_eq_hyp_2702 := (prop_fld_480 N n C δ φ hφ).2.2.2
  have h_eq_hyp_614 := (prop_fld_480 N n C δ φ hφ).2.2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min h_le_hyp_12318 hs₀)] with s hs
  intro X c L V Y hX hV hY
  have hs0 : 0 < s := hs.1
  have h_lt_hyp_966 : s < ρ₁ := hs.2.trans_le (min_le_left _ _)
  have h_lt_hyp_476 : s < s₀ := hs.2.trans_le (min_le_right _ _)
  have hb := artin_galois_eq_lem_1764 X c L V Y hX hV hY
  have h_step_hyp_50586 : ball (0 : ℂ) ρ₁ ⊆ ball (0 : ℂ) ρ := ball_subset_ball h_step_hyp_42472
  obtain ⟨W, R, -, h_step_hyp_18884⟩ := hY.2
  have h_mem_hyp_928 : ∀ t ∈ ball (0 : ℂ) ρ₁, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) :=
    fun t ht z hz => (hY.1 t (h_step_hyp_50586 ht) z hz).1
  have h_mem_hyp_2608 : ∀ t ∈ ball (0 : ℂ) ρ₁, Y t 0 = X 0 := fun t ht => (h_step_hyp_18884 t (h_step_hyp_50586 ht)).2.2.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ₁ := mem_ball_self h_le_hyp_12318
  have hYX : ∀ z ∈ closedBall (0 : ℂ) 1, Y 0 z = X z := fun z hz => by
    simpa using (h_step_hyp_18884 0 (h_step_hyp_50586 h0)).2.1 z hz
  have hcan : AnalyticOnNhd ℂ c (closedBall 0 1) := hX.2.2.1.1
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ → ℝ, P = fun t z => C.logDef_16 δ φ (Y t z) (c z) := ⟨_, rfl⟩
  have hchar : ∀ t ∈ ball (0 : ℂ) ρ₁, C.derivLogNormDef δ φ (Y t) =
      Real.circleAverage (P t) 0 1 - C.logDef_16 δ φ (X 0) (c 0) := by
    intro t ht
    subst hP
    rw [h_eq_hyp_2702 (Y t) c (fun z hz => (h_mem_hyp_928 t ht z hz).comp (analyticAt_const.prod analyticAt_id)) hcan
      (fun z hz => hb t ht z hz), h_mem_hyp_2608 t ht]
  have h_step_hyp_50048 : C.derivLogNormDef δ φ X = Real.circleAverage (P 0) 0 1 - C.logDef_16 δ φ (X 0) (c 0) := by
    subst hP
    rw [h_eq_hyp_2702 X c hX.2.1.1 hcan (fun z hz => by rw [← hYX z hz]; exact hb 0 h0 z hz)]
    congr 1
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [hYX z (sphere_subset_closedBall hz)]
  have h_mem_hyp_3302 : ∀ p ∈ closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1, p.1 ∈ ball (0 : ℂ) ρ₁ ∧ p.2 ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => ⟨closedBall_subset_ball h_lt_hyp_966 hp.1, sphere_subset_closedBall hp.2⟩
  have hPc : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (closedBall (0 : ℂ) s ×ˢ sphere (0 : ℂ) 1) := by
    subst hP
    exact PolynomialRingsNs428.cont_eq_lem_218 h_eq_hyp_9156 C.toPair δ φ hφ _ Y c
      (fun p hp => (h_mem_hyp_928 p.1 (h_mem_hyp_3302 p hp).1 p.2 (h_mem_hyp_3302 p hp).2).continuousAt.continuousWithinAt)
      (fun p hp => ((hcan p.2 (h_mem_hyp_3302 p hp).2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt)
      (fun p hp => hb p.1 (h_mem_hyp_3302 p hp).1 p.2 (h_mem_hyp_3302 p hp).2)
  have habs : |s| = s := abs_of_pos hs0
  have h_cont_hyp_154 : ContinuousOn (fun p : ℂ × ℂ => P p.1 p.2) (sphere (0 : ℂ) |s| ×ˢ sphere (0 : ℂ) 1) :=
    hPc.mono (prod_mono (by rw [habs]; exact sphere_subset_closedBall) le_rfl)
  obtain ⟨hint, hswap⟩ := ConvexMeasureNs882.integrable_eq_of_cont_abs_lem_2 P s h_cont_hyp_154
  have h_eq_hyp_2580 := ConvexMeasureNs734.integrable_eq_of_cont_abs_lem_4 P s h_cont_hyp_154
  have h_cont_hyp_122 : ContinuousOn (P 0) (sphere (0 : ℂ) 1) :=
    hPc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨mem_closedBall_self hs0.le, hz⟩)
  have h_eq_hyp_5702 := PolynomialRingsNs428.cont_eq_lem_304 prop_fld_480 C δ φ T hφ X c L V hX hV
  have hK : EqOn (fun t => C.derivLogNormDef δ φ (Y t))
      (fun t => Real.circleAverage (P t) 0 1 - C.logDef_16 δ φ (X 0) (c 0)) (sphere (0 : ℂ) |s|) := by
    intro t ht
    rw [habs] at ht
    exact hchar t (sphere_subset_ball h_lt_hyp_966 ht)
  have h_integrable_hyp_68 : CircleIntegrable (fun t => Real.circleAverage (P t) 0 1 - C.logDef_16 δ φ (X 0) (c 0)) 0 s :=
    hint.sub (circleIntegrable_const _ _ _)
  refine ⟨(circleIntegrable_congr hK).2 h_integrable_hyp_68, ?_⟩
  have matrix_linear_exists_lem_288 : ∀ z ∈ sphere (0 : ℂ) |1|, Real.circleAverage (fun t => P t z) 0 s ≤
      P 0 z + s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η) := by
    intro z hz
    subst hP
    rw [abs_one] at hz
    have deriv_card_coeff_prop_lem : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hmem : ∀ u ∈ closedBall (0 : ℂ) 1, (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁ := by
      intro u hu
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
      rw [mem_closedBall_zero_iff] at hu
      nlinarith
    have hopen : IsOpen {u : ℂ | (s : ℂ) * u ∈ ball (0 : ℂ) ρ₁} :=
      isOpen_ball.preimage (continuous_const.mul continuous_id)
    have matrixLinearDef_1242 : ∀ u : ℂ, AnalyticAt ℂ (fun u : ℂ => ((s : ℂ) * u, z)) u := fun u => by fun_prop
    have h_mem_hyp_1758 : ∀ u ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun u => Y ((s : ℂ) * u) z) u := fun u hu =>
      AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun u : ℂ => ((s : ℂ) * u, z))
        (h_mem_hyp_928 _ (hmem u hu) z deriv_card_coeff_prop_lem) (matrixLinearDef_1242 u)
    have hbu : ∀ u ∈ closedBall (0 : ℂ) 1, ∀ᶠ v in 𝓝 u, C.LinearRecurrenceNs4 (Y ((s : ℂ) * v) z) ((fun _ : ℂ => c z) v) :=
      fun u hu => Filter.eventually_of_mem (hopen.mem_nhds (hmem u hu)) fun v core_arithmetic_eq_lem_15176 => hb _ core_arithmetic_eq_lem_15176 z deriv_card_coeff_prop_lem
    have matrix_eq_zero_lem_168 := ConvexMeasureNs2164.convex_measure_le_lem_942 hG (fun u => C.logDef_16 δ φ (Y ((s : ℂ) * u) z) (c z))
      (s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η))
      (fun u hu => (h_eq_hyp_614 _ (fun _ => c z) u (h_mem_hyp_1758 u hu) analyticAt_const (hbu u hu)).1) (by
        intro u hu
        have hu' : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
        rw [(h_eq_hyp_614 _ (fun _ => c z) u (h_mem_hyp_1758 u hu') analyticAt_const (hbu u hu')).2]
        have hd : deriv (fun u => Y ((s : ℂ) * u) z) u = (s : ℂ) • deriv (fun t => Y t z) ((s : ℂ) * u) :=
          deriv_comp_mul_left (f := fun t => Y t z) (c := (s : ℂ)) (x := u)
        rw [hd, Complex.coe_smul, convex_measure_eq_lem_4376]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        apply sumDef_264 X c L V Y hX hV hY _ _ z hz
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
        rw [mem_ball_zero_iff] at hu
        nlinarith)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    simp only [mul_zero, add_zero] at matrix_eq_zero_lem_168 ⊢
    linarith
  have h_integrable_hyp_70 : CircleIntegrable (fun z => P 0 z + s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) 0 1 :=
    (h_cont_hyp_122.add (continuousOn_const.mul (h_eq_hyp_5702.add continuousOn_const))).circleIntegrable zero_le_one
  have hmono := Real.circleAverage_mono h_eq_hyp_2580 h_integrable_hyp_70 matrix_linear_exists_lem_288
  have hsplit : Real.circleAverage (fun z => P 0 z + s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) 0 1 =
      Real.circleAverage (P 0) 0 1 + s ^ 2 * (Real.circleAverage (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) 0 1 + η) := by
    have hf1 : CircleIntegrable (P 0) 0 1 := h_cont_hyp_122.circleIntegrable zero_le_one
    have hf2 : CircleIntegrable (fun z => C.sum_eq_lem_32 δ φ (X z) (V z)) 0 1 := h_eq_hyp_5702.circleIntegrable zero_le_one
    rw [Real.circleAverage_fun_add (f₂ := fun z => s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) hf1
      ((continuousOn_const.mul (h_eq_hyp_5702.add continuousOn_const)).circleIntegrable zero_le_one)]
    congr 1
    have e : (fun z => s ^ 2 * (C.sum_eq_lem_32 δ φ (X z) (V z) + η)) = fun z => s ^ 2 • (C.sum_eq_lem_32 δ φ (X z) (V z) + η) := rfl
    rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_add hf2 (circleIntegrable_const η 0 1),
      Real.circleAverage_const, smul_eq_mul]
  rw [Real.circleAverage_congr_sphere hK, Real.circleAverage_fun_sub hint (circleIntegrable_const _ _ _),
    Real.circleAverage_const, hswap, h_step_hyp_50048]
  linarith

end Arithmetic2.Hyperbolic.Log2
