module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ArtinGaloisLe
import Proofs.CoreArithmetic.AnalyticZeroFreeZmodLeAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_5760 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : towerBound → Box q} (hX : MatrixLinearNs1134 X) (α : σ) :
    MatrixLinearNs1134 fun o => X o α := by
  exact ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := fun β o => X o β)).mp hX).1 α

theorem convex_measure_eq_lem_6552 (e : CombinatoricsGraphPairNs Unit Empty σ) : ¬ e.IsSchemesCurvesEqPred360 (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [CombinatoricsGraphPairNs.up, CombinatoricsGraphPairNs.lo] at h

theorem convex_measure_eq_lem_2856 (e : CombinatoricsGraphPairNs Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem convex_measure_eq_lem_1410 (e : CombinatoricsGraphPairNs Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : towerBound → Box q}
    (hX : MatrixLinearNs1134 X) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have coeff_ne_zero_of_val_lem : e.up () ≠ e.lo () := fun h => convex_measure_eq_lem_6552 e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases convex_measure_eq_lem_2856 e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne coeff_ne_zero_of_val_lem]
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.ofBijective _ hbij)

theorem core_arithmetic_ne_zero_lem_216 (e : CombinatoricsGraphPairNs Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : CoreArithmeticNs3364}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (st α)) (s : ℤ) (X : towerBound → Box q) :
    (tensorLiouvilleDef_10 (e.wittSubspaceDef_454 s) (e.core_arithmetic_prop_lem_1088 s) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      (J (e.up ())).Y (fun o => e.wittSubspaceDef_454 s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.wittSubspaceDef_454 s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => CombinatoricsGraphPairNs.core_arithmetic_eq_lem_1172 e s (X o) (e.lo ()) (convex_measure_eq_lem_6552 e)
  show (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => e.wittSubspaceDef_454 s (X o)) = _
  rw [convex_measure_eq_lem_5282 e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem zmod_ne_of_prime_lem (e : CombinatoricsGraphPairNs Unit Empty σ) {sc : CoreArithmeticNs3364} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (st α)) {X : towerBound → Box q} (hX : MatrixLinearNs1134 X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧
      card_abs_prod_le_lem (fun o => E₁ o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => X o (e.up ())) o) ≤ sc.τ ∧
      card_abs_prod_le_lem (fun o => E₂ o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
  have h_ne_zero_hyp_1918 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    push_cast
    linarith only [h_mem_hyp_3346, h_ne_zero_hyp_1918, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := zmod_ne_lem_20 (convex_measure_eq_lem_1410 e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem tensor_liouville_le_lem_172 {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have val_fld_2864 : 0 < T := by linarith
  have h_log_height_hyp_12 : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have h_log_le_hyp_614 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log val_fld_2864]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos val_fld_2864, e2]
  apply Real.exp_le_exp.2
  linarith

theorem core_arithmetic_le_lem_104 {T G t Λ : ℝ} (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans h_step_hyp_47444
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have h_le_hyp_7066 : 1 ≤ t * G := by nlinarith
  have h_ne_zero_hyp_1812 : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT h_ne_zero_hyp_1506
      _ = t * G * T := by ring
  have h_step_hyp_20156 : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left h_le_hyp_7066 val_fld_2864
      _ = t * G * T := by ring
  have h_le_hyp_7060 : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have h_step_hyp_14776 : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) h_ne_zero_hyp_1506
  have h_le_hyp_15052 : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have h_le_hyp_12210 : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul h_le_hyp_15052 h_step_hyp_20156 val_fld_2864 (by positivity)
  have h_lt_hyp_2034 : 0 < G * T ^ 2 := by positivity
  have h_le_hyp_5768 : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have h_log_le_hyp_390 : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul h_ne_zero_hyp_1812 h_le_hyp_15052 (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ h_lt_hyp_2034]; linarith
  have h_eq_hyp_1090 : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have h_le_hyp_4022 : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg h_le_hyp_5768
  have h_le_hyp_5122 : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos h_lt_hyp_2034
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at h_le_hyp_4022 h_le_hyp_5122 ⊢
  generalize 1 / (G * T ^ 2) = I at hinv h_eq_hyp_1090 ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at h_ne_zero_hyp_1812 h_step_hyp_20156 h_le_hyp_7060 h_le_hyp_15052 h_le_hyp_12210 hK1 hcx h_le_hyp_5122 hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h_eq_hyp_6708 : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_hyp_7894 : x ≤ x ^ 4 := by simpa using h_eq_hyp_6708 (a := 1) (b := 4) (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) h_le_hyp_5122 h_le_hyp_4022 (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) h_le_hyp_4022
    linarith
  have h_ne_zero_hyp_872 : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 h_ne_zero_hyp_872 ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have h_sum_hyp_82 : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have prop_fld_1538 : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have h_step_hyp_480 : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul h_sum_hyp_82 h_le_hyp_7060 (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at prop_fld_1538 h_step_hyp_480 ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ h_lt_hyp_2034.le h_le_hyp_12210 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := h_eq_hyp_6708 (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ prop_fld_1538 h_step_hyp_480 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := h_eq_hyp_6708 (by norm_num)
      _ ≤ Λ := hΛ
  · have h_le_hyp_11630 : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ prop_fld_1538 h_step_hyp_480 10
        _ = x ^ 60 := by ring
    have h_eq_hyp_32 : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := h_eq_hyp_6708 (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := h_eq_hyp_6708 (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) h_le_hyp_6862)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ val_fld_2864 h_step_hyp_20156 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := h_eq_hyp_6708 (by norm_num)
      _ ≤ Λ := hΛ

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508
