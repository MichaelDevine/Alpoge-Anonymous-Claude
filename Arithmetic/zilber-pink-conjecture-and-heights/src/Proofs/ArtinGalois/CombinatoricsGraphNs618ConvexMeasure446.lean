module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private lemma convex_measure_prop_lem_446 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b)
    (hc : ConvexMeasureNs1910 n c) : ConvexMeasureNs1910 n (a + b + c) := by
  obtain ⟨matrix_eq_lem_2602, ⟨MatrixLinearNs1932, h_step_hyp_42998⟩, artin_galois_eq_lem_276, norm_abs_le_lem_50⟩ := ha
  obtain ⟨coreArithmeticDef_2492, ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩, cont_sum_eq_lem_2, surjDef_24⟩ := hb
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, ⟨MatrixLinearNs2072, hBc⟩, supp_coeff_eq_lem_16, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨MatrixLinearNs1932 + matrixDetMatrixDef_18 + MatrixLinearNs2072, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((matrix_eq_lem_2602 m).add (coreArithmeticDef_2492 m)).add (polynomial_rings_eq_of_matrix_lem_166 m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (h_step_hyp_42998 m μ) (h_step_hyp_18248 m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (artin_galois_eq_lem_276 m μ) (cont_sum_eq_lem_2 m μ)) (supp_coeff_eq_lem_16 m μ)
  · simp [norm_abs_le_lem_50 m hm, surjDef_24 m hm, zc m hm]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_prime_card_lem {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, ConvexMeasureNs1910 n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (h_not_hyp_12 : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (h_le_hyp_8948 : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.ConvexMeasureNs74 ω S n a₁ β q B₁ e₁) (h₂ : w.ConvexMeasureNs74 ω S n a₂ β q B₂ e₂) (h₃ : w.ConvexMeasureNs74 ω S n a₃ β q B₃ e₃) :
    w.ConvexMeasureNs74 ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases coeff_ne_zero_of_val_lem : Nonempty σ
  · obtain ⟨α₀⟩ := coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_3242
    have diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, h_eq_hyp_1520⟩ := h_eq_hyp_5914 α₀
      have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have h_ne_zero_hyp_608 : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg polynomial_rings_eq_lem_774
      have h_step_hyp_14350 : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have h_step_hyp_8564 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.prop_fld_2172 P hP
      have h_lt_hyp_200 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := h_eq_hyp_1520 P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) h_mem_hyp_3346
        _ ≤ S := h_step_hyp_14350
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have h_eq_hyp_9164 := hst a₁ (by simp)
    have h_eq_hyp_1700 := hst a₂ (by simp)
    have h_eq_hyp_2520 := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : ConvexMeasureShapesNs ω S n a₁ := ⟨fun P hP => ⟨h_eq_hyp_9164 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, diff_on_diff_exists_lem_8⟩
    have hS₂ : ConvexMeasureShapesNs ω S n a₂ := ⟨fun P hP => ⟨h_eq_hyp_1700 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, diff_on_diff_exists_lem_8⟩
    have h_mvpoly_poly_eq_hyp_42 : ConvexMeasureShapesNs ω S n a₃ := ⟨fun P hP => ⟨h_eq_hyp_2520 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, diff_on_diff_exists_lem_8⟩
    have h_mem_hyp_4196 : ConvexMeasureShapesNs ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => convex_measure_prop_lem_446 (h_eq_hyp_9164 P hP α) (h_eq_hyp_1700 P hP α) (h_eq_hyp_2520 P hP α), hle P⟩, hcard, diff_on_diff_exists_lem_8⟩
    have h_sum_hyp_230 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have h_step_hyp_46852 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have h_sum_mem_hyp_34 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have h_le_hyp_14602 : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_8 (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [h_sum_hyp_230]; exact h_mem_hyp_4196) h_eq_hyp_5914 (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [h_step_hyp_46852]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [h_sum_hyp_230, h_step_hyp_46852, h_sum_mem_hyp_34] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have h_step_hyp_35970 := CombinatoricsGraphNs232.ConvexMeasureNs74.exp_le_of_measurable_lem hreg h_mem_hyp_4196 hσ h_eq_hyp_5914 (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have h_eq_hyp_9734 : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [h_eq_hyp_9734] at h_step_hyp_35970
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (h_step_hyp_35970 X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
    intro X hX
    have core_arithmetic_le_lem_6392 : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.ConvexMeasureNs1088 ω S n b (fun α o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, core_arithmetic_eq_zero_lem_46, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (core_arithmetic_eq_zero_lem_46 P)) hfe
    have h2 := core_arithmetic_le_lem_6392 (h₂ X hX)
    have h3 := core_arithmetic_le_lem_6392 (h₃ X hX)
    have h_eq_hyp_9734 : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [h_eq_hyp_9734]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end AnalyticZeroFree.Field.Quantitative
