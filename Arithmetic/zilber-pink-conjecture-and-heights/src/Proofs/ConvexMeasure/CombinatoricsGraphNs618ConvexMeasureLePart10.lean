module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs2216
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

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

theorem convex_measure_eq_of_galois_measurable_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S : ℝ}
    {n : ℕ} {V : Fin 2 → towerBound → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : ConvexMeasureNs1910 i₀ om) (h_lt_hyp_1790 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w.ArtinGaloisNs2378 ω S n (fun _ => ![om, om]) V) :
    w.ArtinGaloisNs2378 ω S n (fun _ => ![convexMeasureDef_308 γ e om, convexMeasureDef_146 e om]) V := by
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

theorem log_le_lem_1142 {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (h_mem_hyp_1054 : c ≤ S) (hG : 1 ≤ G)
    (h_log_le_hyp_990 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_log_height_hyp_40 : σ ≤ S) (val_fld_4140 : 1 ≤ lam) (h_le_hyp_3434 : lam ≤ G) (h_le_hyp_12318 : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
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
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t1 : 2 * (σ + 1) ≤ 2 * S + 2 := by linarith
  have t2 : 40 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_log_le_hyp_990 h_log_le_hyp_1068 (by positivity)
  have matrix_linear_le_lem_2088 : (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul hC hL' h_le_hyp_4022 (by positivity)
  have val_fld_1558 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_14704 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2 : 40 * (4 * S ^ 3) * S = 160 * S ^ 4 := by ring
  have matrix_linear_eq_lem_9940 : (17 * S ^ 3) * (202 * S ^ 2) = 3434 * S ^ 5 := by ring
  have h_step_hyp_61424 : 0 ≤ 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
    have : 0 ≤ 40 * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_log_le_hyp_1068
    have : 0 ≤ (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := mul_nonneg (by positivity) h_le_hyp_4022
    linarith
  have hX : 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 4000 * S ^ 5 := by nlinarith
  have h_le_hyp_12202 : (4000 : ℝ) ≤ S ^ 24 := by
    calc (4000 : ℝ) ≤ 100 ^ 24 := by norm_num
      _ ≤ S ^ 24 := pow_le_pow_left₀ (by norm_num) hS 24
  have key : S * (4000 * S ^ 5) ≤ S ^ 30 := by
    have e : S ^ 30 = S ^ 6 * S ^ 24 := by ring
    have e' : S * (4000 * S ^ 5) = S ^ 6 * 4000 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left h_le_hyp_12202 (by positivity)
  have e : 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) = c * (2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀)) := by ring
  rw [e]
  calc _ ≤ S * (4000 * S ^ 5) := mul_le_mul h_mem_hyp_1054 hX h_step_hyp_61424 hS0.le
    _ ≤ S ^ 30 := key

theorem log_le_lem_458 {S G σ lam ρ₀ B c : ℝ} (hS : 100 ≤ S) (h_step_hyp_57512 : S ^ 50 ≤ G) (h_log_le_hyp_990 : Real.log G ≤ S)
    (hσ : 1 ≤ σ) (h_log_height_hyp_40 : σ ≤ S) (hc0 : 0 ≤ c) (h_mem_hyp_1054 : c ≤ S) (h_le_hyp_11608 : 0 ≤ lam) (h_le_hyp_3434 : lam ≤ G)
    (h_le_hyp_1488 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B) (hB : B ≤ G) :
    lam * (B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have h_eq_hyp_4278 : 100 * S ≤ S ^ 2 := by nlinarith
  have h_le_hyp_10120 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_step_hyp_57512
  have h_le_hyp_14070 : 200 * S ^ 5 ≤ S ^ 10 := by
    have e : S ^ 10 = S ^ 5 * S ^ 5 := by ring
    have h5 : (200 : ℝ) ≤ S ^ 5 := by
      calc (200 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have val_fld_2938 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_step_hyp_57512
  have h_le_hyp_64 : (100 : ℝ) ≤ G := le_trans (le_trans hS (le_self_pow₀ hS1 (by norm_num))) h_step_hyp_57512
  have h_log_le_hyp_1068 : 0 ≤ Real.log G := Real.log_nonneg val_fld_2938
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have t1 : 2 * c * (σ + 1) ≤ 2 * S * (S + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have t2 : 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * S * (4 * S ^ 3) * S :=
    mul_le_mul (mul_le_mul (by linarith) hA (by positivity) (by positivity)) h_log_le_hyp_990 h_log_le_hyp_1068 (by positivity)
  have val_fld_1558 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have val_fld_3972 : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_le_hyp_14704 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have e2 : 2 * S * (S + 1) = 2 * S ^ 2 + 2 * S := by ring
  have matrix_linear_eq_lem_9940 : 40 * S * (4 * S ^ 3) * S = 160 * S ^ 5 := by ring
  have hB' : B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by nlinarith
  have h_le_hyp_490 : 0 ≤ B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := by
    have : 0 ≤ 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_log_le_hyp_1068
    have : 0 ≤ 2 * c * (σ + 1) := by positivity
    linarith
  have e : G ^ 3 = G * G ^ 2 := by ring
  rw [e]
  exact mul_le_mul h_le_hyp_3434 hB' h_le_hyp_490 (by linarith)

end AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs2216
