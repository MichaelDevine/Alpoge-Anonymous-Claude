import Mathlib
import Proofs.CoreArithmetic.ACoreArithmeticLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs164CoreArithmeticCard
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs980NormEq388

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs980

open Polynomial Metric PolynomialRingsNs360.A.CombinatoricsGraphNs164

noncomputable section

section

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)] {N δ : ℕ}

def combinatoricsGraphDef_180 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι)
    (l : Fin (K + 1)) : ℝ :=
  ∑ α, ∑ i, ‖coreArithmeticDef_2576 K g (w a α) l i‖

def ArtinGaloisNs444 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (a : ι) (α : J a)
    (l : Fin (K + 1)) : ℂ[X] :=
  sumDef_218 (fun i => coreArithmeticDef_2576 K g (w a α) l i)

def combinatoricsGraphDef_76 (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) : Finset ℂ := by
  classical
  exact insert 0 (Finset.univ.biUnion fun x : (Σ a, J a × Fin (K + 1)) =>
    (ArtinGaloisNs444 K g w x.1 x.2.1 x.2.2).roots.toFinset)

def ArtinGaloisMemNs (K : ℕ) : Fin (K + 1) → ℤ := fun l => ((l : ℕ) : ℤ)

def IsExpNormAbsNePred (K : ℕ) (g : Fin N → ℂ → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (L Y : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ u.im ≤ Y ∧ L * ‖complexAnalyticDef_42 u‖ ≤ 1 ∧
    (∀ a, CoreArithmeticNs3170 (combinatoricsGraphDef_180 K g w a) (ArtinGaloisMemNs K) L (-2 * Real.pi * u.im)) ∧ ∀ z ∈ combinatoricsGraphDef_76 K g w, 1 ≤ ‖u - z‖}

theorem norm_ne_of_exp_lem {K : ℕ} (b : Fin (K + 1) → ℝ) (L : ℝ) (u : ℂ) (k : Fin (K + 1))
    (h : ∀ l, l ≠ k → L * b l * Real.exp ((ArtinGaloisMemNs K l : ℝ) * (-2 * Real.pi * u.im)) ≤
      b k * Real.exp ((ArtinGaloisMemNs K k : ℝ) * (-2 * Real.pi * u.im))) :
    ∀ l, l ≠ k → L * b l * ‖complexAnalyticDef_42 u‖ ^ (l : ℕ) ≤ b k * ‖complexAnalyticDef_42 u‖ ^ (k : ℕ) := by
  intro l hl
  rw [exp_norm_eq_lem_42, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simpa [ArtinGaloisMemNs] using h l hl

theorem sum_prop_lem_116 {K : ℕ} (g : Fin N → ℂ → ℂ) (v : Fin (δ + 1) → Fin N → ℂ) (u : ℂ) :
    coreArithmeticDef_16 K g v u = ∑ l : Fin (K + 1), complexAnalyticDef_42 u ^ (l : ℕ) * ∑ i, coreArithmeticDef_2576 K g v l i * u ^ (i : ℕ) := by
  unfold coreArithmeticDef_16 sumDef_556
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [core_arithmetic_eq_zero_lem_1014]
  ring

theorem combinatorics_graph_prop_of_card_norm_lem_2 (val_fld_918 : PolynomialRingsNs1828) {K : ℕ} (g : Fin N → ℂ → ℂ) (c : ∀ a, ℂ → J a → ℂ)
    (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η L IsMatrixLinearEqPred1664 Y : ℝ) (m : ℕ)
    (hr0 : 0 < r) (h_lt_hyp_1032 : 0 ≤ η) (val_fld_1586 : 4 ≤ L) (h_step_hyp_23234 : 0 ≤ IsMatrixLinearEqPred1664) (hY : 1 ≤ Y)
    (matrix_eq_zero_lem_168 : ∀ a, Fintype.card (J a) ≤ m)
    (h_le_hyp_4864 : (IsMatrixLinearEqPred1664 + K) * m * (δ + 1) * 2 ^ δ * (Y + 2) ^ (2 * δ) ≤ η * L)
    (hT : ∀ a α, ∀ u, ‖complexAnalyticDef_42 u‖ ≤ 1 / 4 → ‖sumDef_542 g (w a α) u - coreArithmeticDef_16 K g (w a α) u‖ ≤
      IsMatrixLinearEqPred1664 * ‖coreArithmeticDef_2576 K g (w a α)‖ * ‖complexAnalyticDef_42 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ)
    (coeff_ne_zero_of_val_lem : ∀ a, ∃ α, coreArithmeticDef_2576 K g (w a α) ≠ 0)
    (hc : ∀ a α, ∀ u ∈ MatrixLinearNs4, c a u α = sumDef_542 g (w a α) u) :
    CoreArithmeticNs1474 c r η (IsExpNormAbsNePred K g w L Y) ((combinatoricsGraphDef_76 K g w).card * (Real.log (Y + 1) / Real.log 2 + 2) *
      (K + 1) ^ Fintype.card ι * (8 / (r * (1 / (2 * (δ : ℝ) + 2))) + 2) ^ 2) := by
  classical
  have h_le_hyp_11494 : 0 < 1 / (2 * (δ : ℝ) + 2) := by positivity
  have h_mem_hyp_1264 : (0 : ℂ) ∈ combinatoricsGraphDef_76 K g w := by unfold combinatoricsGraphDef_76; exact Finset.mem_insert_self _ _
  have h_mem_hyp_3570 : ∀ a α l, ∀ z ∈ (ArtinGaloisNs444 K g w a α l).roots, z ∈ combinatoricsGraphDef_76 K g w := by
    intro a α l z hz
    unfold combinatoricsGraphDef_76
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨⟨a, (α, l)⟩, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ u : ℂ, ∃ z ∈ combinatoricsGraphDef_76 K g w, ∀ z' ∈ combinatoricsGraphDef_76 K g w, ‖u - z‖ ≤ ‖u - z'‖ := fun u =>
    (combinatoricsGraphDef_76 K g w).exists_min_image (fun z => ‖u - z‖) ⟨0, h_mem_hyp_1264⟩
  choose matrixMatrixDef_208 h_norm_sum_le_hyp_2 h_ideal_mem_hyp_2 using artin_galois_exists_of_submodule_matrix_lem
  let kf : ℂ → ι → Fin (K + 1) := fun u a =>
    if h : CoreArithmeticNs3170 (combinatoricsGraphDef_180 K g w a) (ArtinGaloisMemNs K) L (-2 * Real.pi * u.im) then h.choose else 0
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨h_step_hyp_43374, h_sum_hyp_278, h_step_hyp_52810⟩ := card_le_lem_994 (Real.log 2) 0 (Real.log (Y + 1)) h_log_eq_hyp_6
  have polynomial_rings_eq_lem_496 : ∀ a l, 0 ≤ combinatoricsGraphDef_180 K g w a l := fun a l =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h_norm_le_hyp_18 : ∀ u ∈ IsExpNormAbsNePred K g w L Y, ‖u‖ ≤ Y + 1 := by
    rintro u ⟨⟨h1, h2, h3⟩, h4, -⟩
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    linarith
  have h_step_hyp_52890 : ∀ u ∈ IsExpNormAbsNePred K g w L Y, 1 ≤ ‖u - matrixMatrixDef_208 u‖ ∧ ‖u - matrixMatrixDef_208 u‖ ≤ Y + 1 := fun u hu =>
    ⟨hu.2.2.2.2 _ (h_norm_sum_le_hyp_2 u), (h_ideal_mem_hyp_2 u 0 h_mem_hyp_1264).trans (by simpa using h_norm_le_hyp_18 u hu)⟩
  have hq : ∀ u ∈ IsExpNormAbsNePred K g w L Y, 0 < ‖complexAnalyticDef_42 u‖ ∧ ‖complexAnalyticDef_42 u‖ ≤ 1 / 4 := by
    intro u hu
    have h3 := hu.2.2.1
    have hp : 0 < ‖complexAnalyticDef_42 u‖ := by rw [exp_norm_eq_lem_42]; exact Real.exp_pos _
    refine ⟨hp, ?_⟩
    nlinarith
  have hkf : ∀ u ∈ IsExpNormAbsNePred K g w L Y, ∀ a, ∀ l, l ≠ kf u a →
      L * combinatoricsGraphDef_180 K g w a l * ‖complexAnalyticDef_42 u‖ ^ (l : ℕ) ≤ combinatoricsGraphDef_180 K g w a (kf u a) * ‖complexAnalyticDef_42 u‖ ^ (kf u a : ℕ) := by
    intro u hu a
    have h := hu.2.2.2.1 a
    have : kf u a = h.choose := by simp only [kf, dif_pos h]
    rw [this]
    exact norm_ne_of_exp_lem _ L u _ h.choose_spec
  have h_lt_hyp_1746 : ∀ u ∈ IsExpNormAbsNePred K g w L Y, ∀ a, 0 < combinatoricsGraphDef_180 K g w a (kf u a) := by
    intro u hu a
    obtain ⟨α0, hα0⟩ := coeff_ne_zero_of_val_lem a
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hα0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
    have hbl : 0 < combinatoricsGraphDef_180 K g w a l := by
      refine lt_of_lt_of_le (norm_pos_iff.2 hi) ?_
      exact (Finset.single_le_sum (f := fun i => ‖coreArithmeticDef_2576 K g (w a α0) l i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun α => ∑ i, ‖coreArithmeticDef_2576 K g (w a α) l i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α0))
    by_cases hlk : l = kf u a
    · rw [← hlk]; exact hbl
    · have h1 := hkf u hu a l hlk
      have hqp := (hq u hu).1
      have h2 : 0 < L * combinatoricsGraphDef_180 K g w a l * ‖complexAnalyticDef_42 u‖ ^ (l : ℕ) := by positivity
      have h3 : 0 < combinatoricsGraphDef_180 K g w a (kf u a) * ‖complexAnalyticDef_42 u‖ ^ (kf u a : ℕ) := lt_of_lt_of_le h2 h1
      exact pos_of_mul_pos_left h3 (by positivity)

  have hFn : ∀ a (k : Fin (K + 1)) (u0 : ℂ), (∀ z ∈ combinatoricsGraphDef_76 K g w, 1 ≤ ‖u0 - z‖) →
      combinatoricsGraphDef_180 K g w a k ≤ (Fintype.card (J a) : ℝ) * (((δ : ℝ) + 1) *
        (2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (ArtinGaloisNs444 K g w a α k).eval u0)‖)) := by
    intro a k u0 h_norm_le_hyp_172
    have h_abs_hyp_36 : ∀ α i, ‖coreArithmeticDef_2576 K g (w a α) k i‖ ≤
        2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(fun α => (ArtinGaloisNs444 K g w a α k).eval u0)‖ := by
      intro α i
      have hc' : (ArtinGaloisNs444 K g w a α k).coeff i = coreArithmeticDef_2576 K g (w a α) k i := coeff_ne_lem _ i
      rw [← hc']
      refine (coeff_nat_deg_norm_le_lem_8 _ u0 (fun z hz => h_norm_le_hyp_172 z (h_mem_hyp_3570 a α k z hz)) _).trans ?_
      have hd : (ArtinGaloisNs444 K g w a α k).natDegree ≤ δ := coeff_nat_deg_le_lem_70 _
      have hu1 : (1 : ℝ) ≤ 1 + ‖u0‖ := by linarith [norm_nonneg u0]
      have e1 : (2 : ℝ) ^ (ArtinGaloisNs444 K g w a α k).natDegree ≤ 2 ^ δ := pow_le_pow_right₀ (by norm_num) hd
      have e2 : (1 + ‖u0‖) ^ (ArtinGaloisNs444 K g w a α k).natDegree ≤ (1 + ‖u0‖) ^ δ := pow_le_pow_right₀ hu1 hd
      have matrix_linear_eq_lem_9940 : ‖(ArtinGaloisNs444 K g w a α k).eval u0‖ ≤ ‖(fun α => (ArtinGaloisNs444 K g w a α k).eval u0)‖ :=
        norm_le_pi_norm (fun α => (ArtinGaloisNs444 K g w a α k).eval u0) α
      have : (0 : ℝ) ≤ (1 + ‖u0‖) ^ (ArtinGaloisNs444 K g w a α k).natDegree := by positivity
      calc _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ (ArtinGaloisNs444 K g w a α k).natDegree * ‖(ArtinGaloisNs444 K g w a α k).eval u0‖ := by
            gcongr
        _ ≤ 2 ^ δ * (1 + ‖u0‖) ^ δ * ‖(ArtinGaloisNs444 K g w a α k).eval u0‖ := by gcongr
        _ ≤ _ := by gcongr
    unfold combinatoricsGraphDef_180
    refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => h_abs_hyp_36 α i).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine core_arithmetic_prop_of_card_abs_lem c r η _ (fun u => (matrixMatrixDef_208 u, ⌊Real.log ‖u - matrixMatrixDef_208 u‖ / Real.log 2⌋, kf u))
    (combinatoricsGraphDef_76 K g w ×ˢ h_step_hyp_43374 ×ˢ Finset.univ) _ _ ?_ ?_ (by positivity) ?_
  · intro u hu
    obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := h_step_hyp_52890 u hu
    simp only [Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨h_norm_sum_le_hyp_2 u, h_step_hyp_52810 _ (Real.log_nonneg core_arithmetic_eq_lem_3242) (Real.log_le_log (by linarith) has_deriv_eq_lem_62)⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    have h1 : max (Real.log (Y + 1) - 0) 0 = Real.log (Y + 1) := by
      rw [sub_zero]
      exact max_eq_left (Real.log_nonneg (by linarith))
    rw [h1] at h_sum_hyp_278
    push_cast
    have : (0 : ℝ) ≤ (combinatoricsGraphDef_76 K g w).card := by positivity
    have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ Fintype.card ι := by positivity
    calc ((combinatoricsGraphDef_76 K g w).card : ℝ) * ((h_step_hyp_43374.card : ℝ) * ((K : ℝ) + 1) ^ Fintype.card ι)
        ≤ (combinatoricsGraphDef_76 K g w).card * ((Real.log (Y + 1) / Real.log 2 + 2) * ((K : ℝ) + 1) ^ Fintype.card ι) := by
          gcongr
      _ = _ := by ring
  · rintro ⟨ζ, n, convexMeasureDef_372⟩ -
    set h := Real.exp (n * Real.log 2) with hh
    have h_step_hyp_26934 : ∀ u ∈ {u | u ∈ IsExpNormAbsNePred K g w L Y ∧
        (matrixMatrixDef_208 u, ⌊Real.log ‖u - matrixMatrixDef_208 u‖ / Real.log 2⌋, kf u) = (ζ, n, convexMeasureDef_372)},
        u ∈ IsExpNormAbsNePred K g w L Y ∧ matrixMatrixDef_208 u = ζ ∧ kf u = convexMeasureDef_372 ∧ h ≤ ‖u - ζ‖ ∧ ‖u - ζ‖ < 2 * h := by
      rintro u ⟨hu, hf⟩
      simp only [Prod.mk.injEq] at hf
      obtain ⟨hz, hn, hk⟩ := hf
      refine ⟨hu, hz, hk, ?_⟩
      have core_arithmetic_eq_lem_3242 := (h_step_hyp_52890 u hu).1
      have core_arithmetic_prop_of_abs_lem_6 : 0 < ‖u - matrixMatrixDef_208 u‖ := by linarith
      have hfl := Int.floor_le (Real.log ‖u - matrixMatrixDef_208 u‖ / Real.log 2)
      have hlt := Int.lt_floor_add_one (Real.log ‖u - matrixMatrixDef_208 u‖ / Real.log 2)
      rw [hn] at hfl hlt
      rw [le_div_iff₀ h_log_eq_hyp_6] at hfl
      rw [div_lt_iff₀ h_log_eq_hyp_6] at hlt
      rw [← hz]
      constructor
      · rw [hh, ← Real.exp_log core_arithmetic_prop_of_abs_lem_6]
        exact Real.exp_le_exp.2 hfl
      · rw [hh, ← Real.exp_log core_arithmetic_prop_of_abs_lem_6]
        have : Real.exp ((n + 1) * Real.log 2) = 2 * Real.exp (n * Real.log 2) := by
          rw [add_mul, one_mul, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [← this]
        exact Real.exp_lt_exp.2 hlt
    have h_norm_le_hyp_172 : ∀ u ∈ {u | u ∈ IsExpNormAbsNePred K g w L Y ∧
        (matrixMatrixDef_208 u, ⌊Real.log ‖u - matrixMatrixDef_208 u‖ / Real.log 2⌋, kf u) = (ζ, n, convexMeasureDef_372)},
        ∀ a α, ∀ z ∈ (ArtinGaloisNs444 K g w a α (convexMeasureDef_372 a)).roots, h ≤ ‖u - z‖ := by
      intro u hu a α z hz
      obtain ⟨-, hz', -, h_step_hyp_26740, -⟩ := h_step_hyp_26934 u hu
      rw [← hz'] at h_step_hyp_26740
      exact h_step_hyp_26740.trans (h_ideal_mem_hyp_2 u z (h_mem_hyp_3570 a α _ z hz))
    apply val_fld_918 ι J c (fun a z α => (ArtinGaloisNs444 K g w a α (convexMeasureDef_372 a)).eval z) _ ζ h (1 / (2 * (δ : ℝ) + 2)) r η
      (Real.exp_pos _) h_le_hyp_11494 hr0 h_lt_hyp_1032
    · intro u hu
      rw [mem_ball, dist_eq_norm]
      exact (h_step_hyp_26934 u hu).2.2.2.2
    · intro u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := h_step_hyp_26934 u0 hu0
      have polynomial_rings_le_of_mvpoly_poly_lem_152 := hFn a (convexMeasureDef_372 a) u0 hH.2.2.2.2
      refine ⟨differentiableOn_pi.2 fun α => (Polynomial.differentiable _).differentiableOn, ?_, ?_⟩
      · intro h0
        have abelian_heights_eq_lem_1782 := h_lt_hyp_1746 u0 hH a
        rw [hk] at abelian_heights_eq_lem_1782
        have h_deriv_hyp_28 : (fun α => (ArtinGaloisNs444 K g w a α (convexMeasureDef_372 a)).eval u0) = 0 := h0
        rw [h_deriv_hyp_28, norm_zero] at polynomial_rings_le_of_mvpoly_poly_lem_152
        simp at polynomial_rings_le_of_mvpoly_poly_lem_152
        linarith
      · intro z hz
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
        refine (norm_le_of_nat_deg_lem (ArtinGaloisNs444 K g w a α (convexMeasureDef_372 a)) (coeff_nat_deg_le_lem_70 _) u0 z h
          (fun ρ' h_le_hyp_10960 => h_norm_le_hyp_172 u0 hu0 a α ρ' h_le_hyp_10960) hz).trans ?_
        exact mul_le_mul_of_nonneg_left
          (norm_le_pi_norm (fun α => (ArtinGaloisNs444 K g w a α (convexMeasureDef_372 a)).eval u0) α) (by norm_num)
    · intro u hu u0 hu0 a
      obtain ⟨hH, -, hk, -⟩ := h_step_hyp_26934 u hu
      obtain ⟨h_ne_zero_hyp_280, -, -, -⟩ := h_step_hyp_26934 u0 hu0
      have polynomial_rings_le_of_mvpoly_poly_lem_152 := hFn a (convexMeasureDef_372 a) u0 h_ne_zero_hyp_280.2.2.2.2
      obtain ⟨hqp, hq4⟩ := hq u hH
      refine ⟨(complexAnalyticDef_42 u ^ (convexMeasureDef_372 a : ℕ))⁻¹, ?_⟩
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc a α u (artin_galois_le_lem_3008 hH.1), ArtinGaloisNs444, combinatorics_graph_prop_of_sum_lem_80]
      have h_step_hyp_58940 := hkf u hH a
      rw [hk] at h_step_hyp_58940
      have hest := norm_le_lem_740 (coreArithmeticDef_2576 K g (w a α)) (combinatoricsGraphDef_180 K g w a) (convexMeasureDef_372 a) L IsMatrixLinearEqPred1664 (complexAnalyticDef_42 u) u (sumDef_542 g (w a α) u)
        (fun l => Finset.single_le_sum (f := fun α => ∑ i, ‖coreArithmeticDef_2576 K g (w a α) l i‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ α))
        (by linarith) h_step_hyp_23234 (norm_pos_iff.1 hqp) (by linarith) hH.2.2.1 h_step_hyp_58940
        (by rw [← sum_prop_lem_116]; exact hT a α u hq4)
      refine hest.trans ?_
      set X := ‖(fun α => (ArtinGaloisNs444 K g w a α (convexMeasureDef_372 a)).eval u0)‖ with hX
      have h_step_hyp_61424 : 0 ≤ X := norm_nonneg _
      have h_mem_hyp_2592 : ∀ v ∈ IsExpNormAbsNePred K g w L Y, (1 + ‖v‖) ^ δ ≤ (Y + 2) ^ δ := fun v core_arithmetic_eq_lem_15176 =>
        pow_le_pow_left₀ (by positivity) (by linarith [h_norm_le_hyp_18 v core_arithmetic_eq_lem_15176]) δ
      have h_le_hyp_4022 : 0 < L := by linarith
      rw [div_le_iff₀ h_le_hyp_4022]
      have h_sum_hyp_130 := polynomial_rings_eq_lem_496 a (convexMeasureDef_372 a)
      have h_eq_hyp_1262 : combinatoricsGraphDef_180 K g w a (convexMeasureDef_372 a) ≤ (m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X)) := by
        refine polynomial_rings_le_of_mvpoly_poly_lem_152.trans ?_
        have : (Fintype.card (J a) : ℝ) ≤ m := by exact_mod_cast matrix_eq_zero_lem_168 a
        have := h_mem_hyp_2592 u0 h_ne_zero_hyp_280
        gcongr
      have deriv_coeff_nat_deg_le_lem_6 : (Y + 2) ^ (2 * δ) = (Y + 2) ^ δ * (Y + 2) ^ δ := by rw [two_mul, pow_add]
      rw [deriv_coeff_nat_deg_le_lem_6] at h_le_hyp_4864
      have hK0 : (0 : ℝ) ≤ IsMatrixLinearEqPred1664 + K := by positivity
      calc (1 + ‖u‖) ^ δ * combinatoricsGraphDef_180 K g w a (convexMeasureDef_372 a) * (IsMatrixLinearEqPred1664 + K)
          ≤ (Y + 2) ^ δ * ((m : ℝ) * (((δ : ℝ) + 1) * (2 ^ δ * (Y + 2) ^ δ * X))) * (IsMatrixLinearEqPred1664 + K) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (h_mem_hyp_2592 u hH) h_eq_hyp_1262 h_sum_hyp_130 (by positivity)) hK0
        _ = ((IsMatrixLinearEqPred1664 + K) * m * (δ + 1) * 2 ^ δ * ((Y + 2) ^ δ * (Y + 2) ^ δ)) * X := by ring
        _ ≤ (η * L) * X := mul_le_mul_of_nonneg_right h_le_hyp_4864 h_step_hyp_61424
        _ = η * X * L := by ring

end

end

end PolynomialRingsNs360.A.CombinatoricsGraphNs980
