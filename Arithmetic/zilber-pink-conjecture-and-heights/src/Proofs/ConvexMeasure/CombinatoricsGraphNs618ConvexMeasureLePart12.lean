module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart22
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ArtinGaloisMatrixPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1440
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private lemma convex_measure_le_lem_2364 {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    CoreArithmeticNs3406.IsCoreArithmeticIffPred82 g om i ≤ S := by
  unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_prop_lem_32 {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (h_step_hyp_26646 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (convexMeasureDef_308 γ e om i) := by
  unfold convexMeasureDef_308 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.IsCoreArithmeticIffPred82
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (h_step_hyp_26646.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_prop_lem_44 {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (convexMeasureDef_146 e om i) := by
  unfold convexMeasureDef_146 CoreArithmeticNs3406.convexMeasureDef_146
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem convex_measure_eq_of_galois_measurable_lem {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {V : Fin 2 → towerBound → ℤ} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : ConvexMeasureNs1910 i₀ om) (h_lt_hyp_1790 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : ArtinGaloisNs2378 ω S n (fun _ => ![om, om]) V) :
    ArtinGaloisNs2378 ω S n (fun _ => ![convexMeasureDef_308 γ e om, convexMeasureDef_146 e om]) V := by
  obtain ⟨hmeas, -, hanti, witt_subspace_eq_zero_lem_174⟩ := hom
  have hS1 : 1 ≤ S := by have := h_lt_hyp_1790 0 0; have := (om 0 0).2; linarith
  have h_log_le_hyp_1170 : ∀ i μ, (convexMeasureDef_308 γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold convexMeasureDef_308 CoreArithmeticNs3406.convexMeasureDef_308
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := convex_measure_le_lem_2364 (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => h_lt_hyp_1790 j μ) i
    have h2 := h_lt_hyp_1790 i μ
    linarith
  have h_step_hyp_41574 : ∀ i μ, (convexMeasureDef_146 e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold convexMeasureDef_146 CoreArithmeticNs3406.convexMeasureDef_146
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := h_lt_hyp_1790 i μ
    have h2 := h_lt_hyp_1790 (i + 1) μ
    linarith
  have hX : ConvexMeasureNs1910 n (convexMeasureDef_308 γ e om) := by
    refine ⟨measurable_prop_lem_32 h_step_hyp_26646 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_log_le_hyp_1170 m μ
    · unfold convexMeasureDef_308 CoreArithmeticNs3406.convexMeasureDef_308
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [CoreArithmeticNs3406.IsCoreArithmeticIffPred82]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have matrix_linear_mem_lem_1776 := witt_subspace_eq_zero_lem_174 m (by omega)
      have matrix_linear_ne_zero_lem_38 := witt_subspace_eq_zero_lem_174 (m - 1) (by omega)
      simp [convexMeasureDef_308, CoreArithmeticNs3406.convexMeasureDef_308, CoreArithmeticNs3406.IsCoreArithmeticIffPred82, hm0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, he₀]
  have hY : ConvexMeasureNs1910 n (convexMeasureDef_146 e om) := by
    refine ⟨measurable_prop_lem_44 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_step_hyp_41574 m μ
    · unfold convexMeasureDef_146 CoreArithmeticNs3406.convexMeasureDef_146
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have matrix_linear_mem_lem_1776 := witt_subspace_eq_zero_lem_174 m (by omega)
      have matrix_linear_ne_zero_lem_38 := witt_subspace_eq_zero_lem_174 (m + 1) (by omega)
      simp [convexMeasureDef_146, CoreArithmeticNs3406.convexMeasureDef_146, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P h_step_hyp_36616 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P h_step_hyp_36616
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact h_log_le_hyp_1170 m μ
    · exact h_step_hyp_41574 m μ



theorem val_le_lem_112 {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (h_log_le_hyp_990 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_log_height_hyp_40 : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have h_le_hyp_11494 : 0 < σ := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_le_hyp_11494.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_le_hyp_11494
  have h_log_le_hyp_1068 : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_log_le_hyp_176 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith

theorem log_le_lem_1142 {S G σ lam ρ₀ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (h_log_le_hyp_990 : Real.log G ≤ S) (hσ : 1 ≤ σ)
    (h_log_height_hyp_40 : σ ≤ S) (val_fld_4140 : 1 ≤ lam) (h_le_hyp_3434 : lam ≤ G) (h_le_hyp_12318 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_log_le_hyp_1068 : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_le_hyp_4022 : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) h_le_hyp_3434
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have val_fld_3972 : 1 ≤ S ^ 3 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t2 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_log_le_hyp_990 h_log_le_hyp_1068 (by positivity)
  have matrix_linear_le_lem_2088 : 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 80 * (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul (by linarith) hL' h_le_hyp_4022 (by positivity)
  have val_fld_1558 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_14704 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_6742 : (10 ^ 6 : ℝ) ≤ S ^ 25 := by
    calc (10 ^ 6 : ℝ) ≤ 100 ^ 25 := by norm_num
      _ ≤ S ^ 25 := pow_le_pow_left₀ (by norm_num) hS 25
  have h_le_hyp_10858 : S ^ 30 = S ^ 5 * S ^ 25 := by ring
  have h5 : 0 ≤ S ^ 5 := by positivity
  have key : 10 ^ 6 * S ^ 5 ≤ S ^ 30 := by
    rw [h_le_hyp_10858, mul_comm (10 ^ 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left h_le_hyp_6742 h5
  have e2 : 4 * 10 ^ 4 * (4 * S ^ 3) * S = 160000 * S ^ 4 := by ring
  have matrix_linear_eq_lem_9940 : 80 * (17 * S ^ 3) * (202 * S ^ 2) = 274720 * S ^ 5 := by ring
  nlinarith



private lemma convex_measure_le_lem_768 {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have matrix_linear_eq_lem_9940 : S ^ 3 = S * S ^ 2 := by ring
  have matrix_linear_eq_lem_662 : S ^ 4 = S * S ^ 3 := by ring
  have artin_galois_ne_zero_lem_828 : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have val_fld_2704 : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [matrix_linear_eq_lem_9940]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [matrix_linear_eq_lem_662]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [artin_galois_ne_zero_lem_828]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem log_le_lem_372 {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (h_step_hyp_57512 : S ^ 50 ≤ G)
    (h_log_le_hyp_990 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_log_height_hyp_40 : σ ≤ S) (h_le_hyp_10888 : Real.log Hn ≤ S) (hk : 0 ≤ k) (h_step_hyp_642 : k ≤ G)
    (ht₀ : 1 ≤ t₀) (core_arithmetic_eq_lem_17526 : k * t₀ = lam) (h_le_hyp_3434 : lam ≤ G) (h_le_hyp_1488 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, h_eq_hyp_1038⟩ := convex_measure_le_lem_768 hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_10120 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_step_hyp_57512
  have h_le_hyp_11440 : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have h_le_hyp_24 : G ≤ G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
  have val_fld_4718 : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1506.le
  have h_step_hyp_11102 : G ^ 3 = G * G ^ 2 := by ring
  have h_log_le_hyp_1070 : 0 ≤ Real.log G := Real.log_nonneg val_fld_2938
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← core_arithmetic_eq_lem_17526]; ring
    rw [h1, h_step_hyp_11102]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right h_le_hyp_3434 (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1506.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) h_log_le_hyp_990 h_log_le_hyp_1070 (by positivity)
    have matrix_linear_eq_lem_8308 : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have h_le_hyp_490 : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [h_step_hyp_11102]
    exact mul_le_mul h_le_hyp_3434 hB' h_le_hyp_490 h_ne_zero_hyp_1506.le



theorem convex_measure_le_lem_3188 {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (h_step_hyp_57512 : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (h_le_hyp_7642 : t₀ ≤ lam) (hk : 0 ≤ k) (h_step_hyp_642 : k ≤ G) (h_eq_hyp_96 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with h_step_hyp_6264
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [h_step_hyp_6264, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have h_sum_hyp_82 : S * x = 1 := by rw [h_step_hyp_6264]; field_simp
  have h_lt_hyp_1508 : 0 < S ^ 50 := by positivity
  have h_ne_zero_hyp_1506 : 0 < G := lt_of_lt_of_le h_lt_hyp_1508 h_step_hyp_57512
  have h_step_hyp_31806 : G⁻¹ ≤ x ^ 50 := by
    rw [h_step_hyp_6264, inv_pow]
    exact inv_anti₀ h_lt_hyp_1508 h_step_hyp_57512
  have h_ne_zero_hyp_952 : 0 ≤ G⁻¹ := inv_nonneg.mpr h_ne_zero_hyp_1506.le
  have val_fld_1558 : 0 < S ^ 4 := by positivity
  have matrix_linear_exists_lem_1318 : 0 < t₀ := lt_of_lt_of_le val_fld_1558 ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [h_step_hyp_6264, inv_pow]
    exact inv_anti₀ val_fld_1558 ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ matrix_linear_exists_lem_1318 h_le_hyp_7642).trans hti
  have h_lin_indep_hyp_94 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (matrix_linear_exists_lem_1318.trans_le h_le_hyp_7642).le
  have h_step_hyp_7288 : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, h_sum_hyp_82]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have h_le_hyp_8616 : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_ne_zero_hyp_1506]; exact h_step_hyp_642
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right h_le_hyp_8616 h_ne_zero_hyp_952
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have prop_fld_558 : 0 < x ^ 9 := by positivity
      have h_eq_hyp_5498 : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have h_le_hyp_6364 : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left h_eq_hyp_5498 hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs prop_fld_558.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ h_ne_zero_hyp_952 h_step_hyp_31806 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


end AnalyticZeroFree.ConvexMeasureNs1440
