import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs100TendstoEq598
import Proofs.ComplexAnalytic.ComplexAnalyticNs146NormLe182
import Proofs.ConvexMeasure.ConvexMeasureNs1964NormLe182
import Proofs.ConvexMeasure.ConvexMeasureNs690DiffNormLe

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

private lemma matrix_linear_eq_lem_1656 (hG : CoreArithmeticStruct482) {N : ℕ} {y : Space2 N} (hy : y ≠ 0) (V : Space2 N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : matrixNormDef (c • y) (c • V + a • y) = matrixNormDef y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma sqrt_norm_le_lem_6 {N : ℕ} (v : Space2 N) (i : Fin N) : ‖v i‖ ^ 2 ≤ matrixNormSumDef v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma sqrt_norm_le_lem {N : ℕ} {v : Space2 N} {b : ℝ} (h : matrixNormSumDef v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((sqrt_norm_le_lem_6 v i).trans h))

private lemma norm_le_lem_182 {N : ℕ} (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp [matrixNormSumDef, Finset.mul_sum, mul_pow]

private lemma cont_eq_lem_56 {N : ℕ} : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef; fun_prop

private lemma convex_measure_ne_zero_lem_68 {N : ℕ} : matrixNormSumDef (0 : Space2 N) = 0 := by simp [matrixNormSumDef]

private lemma tensor_liouville_lt_lem_26 {N : ℕ} {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact core_arithmetic_eq_lem_15176 (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (sqrt_norm_le_lem_6 v i)

private lemma tendsto_eq_lem_150 {N : ℕ} {y V : Space2 N} (hy : y ≠ 0) {artinGaloisDef_1116 tensorLiouvilleDef_40 : ℕ → Space2 N}
    (h1 : Tendsto artinGaloisDef_1116 atTop (𝓝 y)) (h2 : Tendsto tensorLiouvilleDef_40 atTop (𝓝 V)) :
    Tendsto (fun k => matrixNormDef (artinGaloisDef_1116 k) (tensorLiouvilleDef_40 k)) atTop (𝓝 (matrixNormDef y V)) := by
  have coeff_ne_zero_of_val_lem : matrixNormSumDef y ^ 2 ≠ 0 := (pow_pos (tensor_liouville_lt_lem_26 hy) 2).ne'
  have hn : Continuous (matrixNormSumDef : Space2 N → ℝ) := cont_eq_lem_56
  have h_eq_hyp_2950 : Continuous (fun p : Space2 N × Space2 N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : Space2 N × Space2 N => matrixNormSumDef p.1 * matrixNormSumDef p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp h_eq_hyp_2950).pow 2)
  have hden : Continuous (fun p : Space2 N × Space2 N => matrixNormSumDef p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : Space2 N × Space2 N => matrixNormDef p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt coeff_ne_zero_of_val_lem
  have h3 : Tendsto (fun k => (artinGaloisDef_1116 k, tensorLiouvilleDef_40 k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma convex_measure_eq_zero_lem_1132 {N : ℕ} (hG : CoreArithmeticStruct482) {y V : Space2 N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : matrixNormDef y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := matrix_linear_eq_lem_1656 hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [matrixNormDef, dotProduct, matrixNormSumDef]

private lemma convex_measure_mem_lem_346 : ∃ cen : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (cen m) ((m : ℝ) + 1) → z ∈ ball (cen m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem convex_measure_eq_lem_6738 : IsCoreArithmeticEqPred564 := by
  intro hL hH hG h_finrank_le_hyp_28 N S hS h_step_hyp_12358
  obtain ⟨hS0, hSc, h_mem_hyp_3180⟩ := hS
  by_contra hcon
  push Not at hcon
  have h_exists_hyp_302 : ∀ k : ℕ, ∃ g : ℂ → Space2 N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ matrixNormDef (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), matrixNormDef (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, h_mem_hyp_1612, h_le_hyp_11880⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact ConvexMeasureNs1964.diff_on_diff_deriv_le_lem_2 hS0 hX h_mem_hyp_1612 (by positivity) h_le_hyp_11880.le
  choose g hgd h_step_hyp_2866 hg0 h_step_hyp_46116 using h_exists_hyp_302
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ h_step_hyp_2866 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ matrixNormSumDef (exp (h z) • g k z) ∧
        matrixNormSumDef (exp (h z) • g k z) ≤ N := by
    intro m k artin_galois_eq_lem_782
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ artin_galois_eq_lem_782
    exact ComplexAnalyticNs146.diff_on_diff_exp_eq_zero_lem hL hG h_finrank_le_hyp_28 hS0 (by positivity) this (by norm_num)
      (hgd k) (h_step_hyp_2866 k) (h_step_hyp_46116 k)
  choose! h h_nat_deg_le_hyp_12 infPlaceFinPlaceDiscrDef h_step_hyp_32836 using hlift
  set G : ℕ → ℕ → ℂ → Space2 N := fun m k z => exp (h m k z) • g k z with h_step_hyp_17858
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with h_step_hyp_45494
  have h_step_hyp_17428 : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [h_step_hyp_17858, h_step_hyp_45494, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have h_eq_hyp_7670 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k artin_galois_eq_lem_782
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ artin_galois_eq_lem_782.le))
    exact (h_nat_deg_le_hyp_12 m k artin_galois_eq_lem_782).cexp.smul ((hgd k).mono hsub)
  have h_step_hyp_45194 : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k artin_galois_eq_lem_782 z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ artin_galois_eq_lem_782.le))
    exact h_mem_hyp_3180 _ (h_step_hyp_2866 k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have h_diff_on_diff_hyp_28 : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k artin_galois_eq_lem_782
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((h_nat_deg_le_hyp_12 (m + 1) k artin_galois_eq_lem_782).mono hsub).sub (h_nat_deg_le_hyp_12 m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with h_step_hyp_60346
  have h_log_le_hyp_632 : 0 ≤ Real.log N := Real.log_nonneg hN
  have h_ne_zero_hyp_1938 : ∀ m, 0 < A m := fun m => by simp only [h_step_hyp_60346]; positivity
  have h_step_hyp_22280 : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k artin_galois_eq_lem_782 z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := h_step_hyp_32836 m k (by omega) z hz
    obtain ⟨sqrtNormIntegralDef, core_arithmetic_eq_lem_20322⟩ := h_step_hyp_32836 (m + 1) k artin_galois_eq_lem_782 z hz'
    change _ ≤ matrixNormSumDef (G m k z) at l1
    change matrixNormSumDef (G m k z) ≤ _ at u1
    change _ ≤ matrixNormSumDef (G (m + 1) k z) at sqrtNormIntegralDef
    change matrixNormSumDef (G (m + 1) k z) ≤ _ at core_arithmetic_eq_lem_20322
    set x := (ψ m k z).re
    have hrel : matrixNormSumDef (G (m + 1) k z) = Real.exp (2 * x) * matrixNormSumDef (G m k z) := by
      rw [h_step_hyp_17428, norm_le_lem_182, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := matrixNormSumDef (G m k z)
    have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log h_le_hyp_1950).symm
    push_cast at sqrtNormIntegralDef
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ core_arithmetic_eq_lem_20322
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ sqrtNormIntegralDef
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [h_step_hyp_60346]; constructor <;> nlinarith
  obtain ⟨cen, hdisj⟩ := convex_measure_mem_lem_346
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (cen m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (cen m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (cen m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (cen m) ((m : ℝ) + 1) with h_step_hyp_61076
  have h_step_hyp_61992 : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have h_step_hyp_29838 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + cen m ∈ ball (cen m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (cen m) ((m : ℝ) + 1), z - cen m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → Space2 N := fun k z => G (idx z) k (z - cen (idx z)) with h_step_hyp_47006
  have h_mem_hyp_4022 : ∀ m k, ∀ z ∈ ball (cen m) ((m : ℝ) + 1), H k z = G m k (z - cen m) := by
    intro m k z hz; simp only [h_step_hyp_47006, hidx m z hz]
  have h_exists_hyp_28 : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (cen m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - cen m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (cen m)) / 2, by linarith, dist y (cen m) + ((m : ℝ) + 1 - dist y (cen m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (cen m), mem_ball.1 hz]
  have h_step_hyp_52890 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (cen m) ((m : ℝ) + 1)) := by
    intro m k artin_galois_eq_lem_782
    refine DifferentiableOn.congr ?_ (fun z hz => h_mem_hyp_4022 m k z hz)
    exact (h_eq_hyp_7670 m k artin_galois_eq_lem_782).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨MatrixLinearNs2806, σ1, hσ1, h_step_hyp_11788, h_step_hyp_14410⟩ := ConvexMeasureNs100.diff_on_diff_tendsto_exists_lem_6 hH h_step_hyp_61992 H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := h_exists_hyp_28 y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(h_step_hyp_52890 m k hk).mono hsub, fun z hz => ?_⟩
    rw [h_mem_hyp_4022 m k z (hsub hz)]
    exact sqrt_norm_le_lem (h_step_hyp_32836 m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - cen (idx z)) with h_step_hyp_60654
  have h_eventually_hyp_40 : ∀ m k, ∀ z ∈ ball (cen m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - cen m) := by
    intro m k z hz; simp only [h_step_hyp_60654, hidx m z hz]
  obtain ⟨h_step_hyp_2070, σ2, hσ2, h_step_hyp_45088, h_step_hyp_7616⟩ := ConvexMeasureNs100.diff_on_diff_tendsto_exists_lem_4 hH h_step_hyp_61992 Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := h_exists_hyp_28 y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := h_diff_on_diff_hyp_28 m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => h_eventually_hyp_40 m k z (hsub hz)), fun z hz => ?_⟩
    rw [h_eventually_hyp_40 m k z (hsub hz)]
    set w := z - cen m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (h_step_hyp_22280 m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (h_ne_zero_hyp_1938 m) hdm hmaps hR hw
    have h_step_hyp_49946 : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have core_arithmetic_eq_of_has_deriv_lem : (ψ m (σ1 k) 0).im = 0 := by
        simp only [h_step_hyp_45494, Complex.sub_im, infPlaceFinPlaceDiscrDef (m + 1) (σ1 k) hk, infPlaceFinPlaceDiscrDef m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), core_arithmetic_eq_of_has_deriv_lem]
      simpa using h_step_hyp_22280 m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have h_measurable_hyp_14 := h_ne_zero_hyp_1938 m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with h_step_hyp_62168
  have hσ : StrictMono σ := hσ1.comp hσ2
  have h_tendsto_hyp_74 : TendstoLocallyUniformlyOn (fun k => H (σ k)) MatrixLinearNs2806 atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_14410 u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  set L : ℕ → ℂ → Space2 N := fun m z => MatrixLinearNs2806 (z + cen m) with h_log_abs_hyp_20
  set Φ : ℕ → ℂ → ℂ := fun m z => h_step_hyp_2070 (z + cen m) with h_step_hyp_9482
  have h_step_hyp_19618 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := h_tendsto_hyp_74.tendsto_at (mem_iUnion.2 ⟨m, h_step_hyp_29838 m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_mem_hyp_4022 m _ _ (h_step_hyp_29838 m z hz), add_sub_cancel_right]
  have h_step_hyp_49830 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := h_step_hyp_7616.tendsto_at (mem_iUnion.2 ⟨m, h_step_hyp_29838 m z hz⟩)
    refine this.congr fun k => ?_
    rw [h_eventually_hyp_40 m _ _ (h_step_hyp_29838 m z hz), add_sub_cancel_right]
  have h_eq_hyp_5348 : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_step_hyp_11788.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, h_step_hyp_29838 m z hz⟩)
  have h_step_hyp_29972 : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    h_step_hyp_45088.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, h_step_hyp_29838 m z hz⟩)
  have h_step_hyp_28892 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (cont_eq_lem_56.tendsto _).comp (h_step_hyp_19618 m z hz)
    have IsSumExistsPred28 : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ matrixNormSumDef (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (h_step_hyp_32836 m (σ k) hk z hz).1)
    rw [h0, convex_measure_ne_zero_lem_68] at IsSumExistsPred28
    exact absurd IsSumExistsPred28 (not_le.2 (Real.exp_pos _))
  have h_finrank_le_hyp_28 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (h_step_hyp_19618 m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (h_step_hyp_45194 m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (h_step_hyp_28892 m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (h_step_hyp_19618 (m + 1) z hz') ?_
    simp only [h_step_hyp_17428]
    exact ((Complex.continuous_exp.tendsto _).comp (h_step_hyp_49830 m z hz)).smul (h_step_hyp_19618 m z hz)
  obtain ⟨f, hfd, artin_galois_exists_lem_314, c, a, hc, core_arithmetic_eq_zero_lem_46, hfd0⟩ :=
    ConvexMeasureNs690.convex_measure_ne_zero_of_diff_on_diff_lem (fun y hy c hc => h_mem_hyp_3180 y hy c hc) L Φ h_eq_hyp_5348 h_finrank_le_hyp_28 h_step_hyp_29972 hrel
  have h_mem_hyp_2506 : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have h_eq_hyp_5540 := h_step_hyp_28892 0 0 h_mem_hyp_2506
  have h_step_hyp_47762 : matrixNormDef (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (cen 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (cen m) ((m : ℝ) + 1)) 0
    have hderiv := ((h_tendsto_hyp_74.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => h_step_hyp_52890 0 (σ k) hk) isOpen_ball).tendsto_at (h_step_hyp_29838 0 0 h_mem_hyp_2506)
    have h_finrank_le_hyp_120 : deriv (L 0) 0 = deriv MatrixLinearNs2806 (0 + cen 0) := by
      simp only [h_log_abs_hyp_20]; exact deriv_comp_add_const _ _ _
    rw [h_finrank_le_hyp_120]
    refine tendsto_nhds_unique (tendsto_eq_lem_150 h_eq_hyp_5540 (h_step_hyp_19618 0 0 h_mem_hyp_2506) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : H (σ k) =ᶠ[𝓝 (0 + cen 0)] fun z => G 0 (σ k) (z - cen 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (h_step_hyp_29838 0 0 h_mem_hyp_2506)) fun z hz => h_mem_hyp_4022 0 _ z hz
    simp only [Function.comp_apply]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have h_diff_hyp_52 : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (h_nat_deg_le_hyp_12 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds h_mem_hyp_2506)
    have h_diff_hyp_76 : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      h_diff_hyp_52.hasDerivAt.cexp.smul h_diff_hyp_76.hasDerivAt
    simp only [h_step_hyp_17858]
    rw [hD.deriv, matrix_linear_eq_lem_1656 hG (fun h0 => hS0 (h0 ▸ h_step_hyp_2866 (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have h_ne_zero_hyp_2052 : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ artin_galois_exists_lem_314 0)
  have coreArithmeticDef_1500 : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => h_step_hyp_12358 f hfd artin_galois_exists_lem_314 z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have witt_subspace_eq_zero_lem_174 := convex_measure_eq_zero_lem_1132 hG h_ne_zero_hyp_2052 coreArithmeticDef_1500
  rw [core_arithmetic_eq_zero_lem_46, hfd0, matrix_linear_eq_lem_1656 hG h_eq_hyp_5540 _ hc, h_step_hyp_47762] at witt_subspace_eq_zero_lem_174
  exact one_ne_zero witt_subspace_eq_zero_lem_174

end Arithmetic2.Hyperbolic
