module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.ArtinGaloisNs38ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs382PrimePrime16
public import Proofs.ArtinGalois.ArtinGaloisNs930ZmodLe32
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs382

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_le_lem_2872 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := convex_measure_eq_lem_7224 (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := convex_measure_eq_lem_7224 ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := convex_measure_eq_lem_7224 (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := convex_measure_eq_lem_7224 u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem artin_galois_prop_of_prime_card_lem_4 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q') (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : towerBound → (α : σ) → convexMeasureDef_696 w.D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 w.D (q' α)} {I I' : Finset CombinatoricsGraphNs16}
    (hd : Disjoint I I') (h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X')) (h_step_hyp_47868 : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I)) (h_step_hyp_5958 : IsConvexMeasureEqPred184 (IsPrimeLePred116 I) Z)
    (hXI : IsConvexMeasureEqPred184 X' (IsPrimeLePred116 I')) (hIX : IsConvexMeasureEqPred184 (IsPrimeLePred116 I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (h_mem_hyp_2154 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.CombinatoricsGraphNs150 P n (tau_2 S) E (zmodZmodDef_186 w fun α o => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α))) →
        dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.CombinatoricsGraphNs150 P n (4 * tau_2 S) E (zmodZmodDef_186 w fun γ o => MatrixLinearNs30.absDef_132 Z X' γ o) ∧
      (dist (w.zmodZmodDef P y) ((((w.zmodZmodDef P y₀ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂
          T • convexMeasureDef_424 (w.A.res P) I) ⊞₂ θ • convexMeasureDef_424 (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (primePrimeDef_16 a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_of_matrix_lem_2
  have h_card_le_hyp_66 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have h_eq_hyp_2368 : 0 ≤ AnalyticZeroFree.tau_2 S := by unfold AnalyticZeroFree.tau_2; positivity
  have h_le_hyp_1150 : AnalyticZeroFree.tau_2 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold AnalyticZeroFree.tau_2
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_le_hyp_5836 : S * AnalyticZeroFree.tau_2 S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * AnalyticZeroFree.tau_2 S = S⁻¹ ^ 19 := by unfold AnalyticZeroFree.tau_2; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_le_hyp_2432 : AnalyticZeroFree.tau_2 S ≤ S * AnalyticZeroFree.tau_2 S := le_mul_of_one_le_left h_eq_hyp_2368 (by linarith)
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have log_height_le_lem_26 : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ AnalyticZeroFree.tau_2 S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact h_eq_hyp_2368
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold AnalyticZeroFree.tau_2
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have h_step_hyp_21332 : MatrixLinearNs1134 Z := (convex_measure_iff_lem_102.1 h_eq_hyp_4346).1
  have h_det_hyp_82 : MatrixLinearNs1134 X' := (convex_measure_iff_lem_102.1 h_eq_hyp_4346).2.1
  have h_step_hyp_25678 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_hyp_4048).trans (h_step_hyp_62604 α)
  have h_step_hyp_19350 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact h_eq_hyp_6070 α P hP
  have h_step_hyp_57700 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ AnalyticZeroFree.tau_2 S := fun α =>
    log_height_le_lem_26 _ _ (by positivity) (h_step_hyp_19350 α)
  have h_step_hyp_26538 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ AnalyticZeroFree.tau_2 S := fun α =>
    log_height_le_lem_26 _ _ (by positivity) ((h_step_hyp_19350 α).trans (h_step_hyp_25678 α))
  have h_eq_hyp_636 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * AnalyticZeroFree.tau_2 S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (log_height_le_lem_26 _ _ (Nat.cast_nonneg _) (h_step_hyp_62604 α)) (by positivity) hS0.le
  have h_step_hyp_3838 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have h_step_hyp_40538 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, witt_fld, _, _, _, _, _, _, dec, matrix_linear_eq_zero_lem_1628, F, F', Q, Q', hinj, h_inj_hyp_128, h_exists_hyp_268, h_step_hyp_51786, hU, h_ne_hyp_228, h_eq_hyp_9686⟩ :=
    artin_galois_exists_lem_94 h_eq_hyp_4346 (m := (P : ℕ) ^ n) (fun α => AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_388 h_le_hyp_1344 (h_step_hyp_3838 α))
      (fun α => AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_388 h_le_hyp_1344 (h_step_hyp_40538 α))
  have h_step_hyp_4904 := ArtinGaloisNs930.convex_measure_prop_of_zmod_lem_174 w hSp h_exists_hyp_268 h_step_hyp_51786 hU (t := 4 * AnalyticZeroFree.tau_2 S)
    (fun α => (h_ne_hyp_228 α).trans ((h_step_hyp_26538 α).trans (by linarith)))
    (fun α => (h_eq_hyp_9686 α).trans ((h_step_hyp_57700 α).trans (by linarith)))
  refine ⟨_, h_step_hyp_4904, fun h_step_hyp_58940 => ?_⟩
  obtain ⟨hA, -, diff_on_diff_exists_lem_8⟩ := id ha
  have h_step_hyp_53200 : ∀ i, ConvexMeasureNs1910 n (a P i) := (hA P hP).1
  have h_mem_hyp_2890 : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have h_step_hyp_63368 : (n : ℝ) * Real.log P ≤ S := diff_on_diff_exists_lem_8 P hP
  have h_eq_hyp_1520 : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_388 h_le_hyp_1344 (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have h_mem_hyp_3630 : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (h_eq_hyp_6070 α P' hP').trans (h_step_hyp_25678 α)
  obtain ⟨-, -, htP⟩ := artin_galois_prop_of_prime_card_lem_12 (by linarith) hω ha h_eq_hyp_1520 h_mem_hyp_3630
    (X := fun α o => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o α) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o α))) (MatrixLinearNs30.convex_measure_eq_lem_4724 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) h_eq_hyp_4346)
  obtain ⟨-, -, -, E'', h_step_hyp_398⟩ := htP P hP
  obtain ⟨artin_galois_eq_lem_9628, h_step_hyp_31070⟩ := ArtinGaloisNs930.artin_galois_prop_of_prime_zmod_lem_30 w hSp h_exists_hyp_268 h_step_hyp_51786 h_eq_hyp_4346 hU h_ne_hyp_228 h_eq_hyp_9686
  have h_log_le_hyp_12 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have h_le_hyp_8318 : ∀ t h : ℝ, 0 ≤ artinGaloisDef_72 t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have h_step_hyp_51768 : ∀ i : σ × (L ≃ₐ[ℚ] L), card_abs_prod_le_lem (fun o => E'' i o ≠ euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2) ≤
        AnalyticZeroFree.tau_2 S + (AnalyticZeroFree.tau_2 S + AnalyticZeroFree.tau_2 S + S * AnalyticZeroFree.tau_2 S) := fun i =>
      (AnalyticZeroFree.MatrixLinearNs30.convex_measure_ne_lem_72 (E'' i)
        (fun o => w.matrix_linear_exists_lem_470 P n (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1)
          (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Z o i.1) (AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' o i.1)))))
        (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (h_step_hyp_398.2 i) ((h_step_hyp_31070 i.1 i.2).trans (by linarith [h_step_hyp_26538 i.1, h_step_hyp_57700 i.1, h_eq_hyp_636 i.1])))
    have h_norm_le_hyp_172 := w.combinatoricsGraphDef_32.log_card_le_of_prime_zmod_lem P h_step_hyp_53200 h_mem_hyp_2890 h_step_hyp_398.1 artin_galois_eq_lem_9628 (by positivity) (by linarith) h_step_hyp_51768
    have h_step_hyp_61312 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E'')
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine h_norm_le_hyp_172.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_card_le_hyp_66 (by linarith))
        (h_le_hyp_8318 _ _)).trans ?_)
      exact CoreArithmeticNs1528.core_arithmetic_le_lem_3114 h_le_hyp_1344 (by positivity) (by linarith) h_log_le_hyp_12 h_step_hyp_63368
    calc dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E'') + dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E'')
            (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_mem_hyp_2154 P hP E'' h_step_hyp_398) h_step_hyp_61312
  have h_mem_hyp_3180 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * AnalyticZeroFree.tau_2 S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * AnalyticZeroFree.tau_2 S ≤ S * AnalyticZeroFree.tau_2 S := mul_le_mul_of_nonneg_right hcard h_eq_hyp_2368
      _ = S⁻¹ ^ 19 := by unfold AnalyticZeroFree.tau_2; field_simp
  have h_step_hyp_50310 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_step_hyp_26538 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_sum_hyp_64 : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => h_step_hyp_57700 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have h_mem_hyp_2262 := MatrixLinearNs30.log_card_le_lem_30 h_step_hyp_21332 hS0.le (fun α => (hq α).1) hcard
  have h_cont_hyp_184 := MatrixLinearNs30.log_card_le_lem_30 h_det_hyp_82 hS0.le (fun α => (hq' α).1) hcard
  have h_log_hyp_482 : 0 ≤ Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h_log_le_hyp_704 : 0 ≤ Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h_inj_hyp_206 := (w.bij_eq_of_prime_lem hSp n).1
  have hη := (ArtinGaloisNs930.log_card_le_of_zmod_lem (w.core P).W' (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) h_inj_hyp_206
    h_step_hyp_21332 hinj (convex_measure_iff_lem_102.1 hU).1 h_ne_hyp_228 (h_step_hyp_50310.trans h_mem_hyp_3180)).trans
      (AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_3546 h_le_hyp_1344 (Finset.sum_nonneg fun α _ => by positivity) h_step_hyp_50310 h_log_hyp_482 h_mem_hyp_2262.2)
  have val_fld_128 := (ArtinGaloisNs930.log_card_le_of_zmod_lem (w.core P).W' (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) h_inj_hyp_206
    h_det_hyp_82 h_inj_hyp_128 (convex_measure_iff_lem_102.1 hU).2.1 h_eq_hyp_9686 (h_sum_hyp_64.trans h_mem_hyp_3180)).trans
      (AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_3546 h_le_hyp_1344 (Finset.sum_nonneg fun α _ => by positivity) h_sum_hyp_64 h_log_le_hyp_704 h_cont_hyp_184.2)
  have h_step_hyp_54444 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2) Q)
      (mvpoly_poly_eq_lem_28 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2) Q')) := by
    let coreArithmeticDef_1016 : convexMeasureDef_696 w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.bij_eq_of_prime_lem hSp n)
    let Φ : (σ → convexMeasureDef_696 w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) coreArithmeticDef_1016).trans (Equiv.curry _ _ _).symm
    convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have h_le_hyp_6890 : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact h_mem_hyp_2890 i j μ
  have h3 := w.combinatoricsGraphDef_32.convex_measure_prop_of_prime_disjoint_lem_2 P h_step_hyp_8564 (θ := θ) h_step_hyp_53200 (fun i μ => h_le_hyp_6890 i 0 μ) h_le_hyp_6890 hd h_step_hyp_21332.1 h_det_hyp_82.1 h_step_hyp_47868 h_step_hyp_5958
    hXI hIX h_step_hyp_54444 hη val_fld_128
    (f := fun i z => w.matrix_linear_exists_lem_470 P n (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i.1)))
    (f' := fun i z => w.matrix_linear_exists_lem_470 P n (i.2 • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z i.1))) (τ' := AnalyticZeroFree.tau_2 S) h_eq_hyp_2368 (by linarith)
    (fun i => (ArtinGaloisNs930.artin_galois_ne_of_prime_zmod_lem w hSp h_exists_hyp_268 (Q := Q) i.1 i.2).trans ((h_ne_hyp_228 i.1).trans (h_step_hyp_26538 i.1)))
    (fun i => (ArtinGaloisNs930.artin_galois_ne_of_prime_zmod_lem w hSp h_step_hyp_51786 (Q := Q') i.1 i.2).trans ((h_eq_hyp_9686 i.1).trans (h_step_hyp_57700 i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * artinGaloisDef_72 (2 * AnalyticZeroFree.tau_2 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_card_le_hyp_66 (by linarith)) (h_le_hyp_8318 _ _)).trans ?_
    exact convex_measure_le_lem_1186 h_le_hyp_1344 (by positivity) (by linarith) h_log_le_hyp_12 h_step_hyp_63368
  have hsplit : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (primePrimeDef_16 a θ P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun i j μ => min (a P i j μ) θ) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2) ⊞₂
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun i j μ => a P i j μ - θ) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2) := by
    have h_step_hyp_13738 := ((artin_galois_prop_of_prime_card_lem_16 ha hσ θ).1 P hP).1
    rw [← AnalyticZeroFree.CombinatoricsGraphNs232.core_arithmetic_eq_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm h_step_hyp_13738 h_step_hyp_4904.1]
    rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_238 w.combinatoricsGraphDef_32 P h_step_hyp_8564 (fun k => h_step_hyp_13738 _) ?_]
    · rfl
    · convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_4904.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := artin_galois_le_lem_2872 (w.zmodZmodDef P y₀)
    (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2))
    (θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') (T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (T • convexMeasureDef_424 (w.A.res P) I) (θ • convexMeasureDef_424 (w.A.res P) I')
  have hfin := AnalyticZeroFree.MatrixLinearNs30.core_arithmetic_le_lem_4212 (f := f₀ P) h_le_hyp_1344 θ.2 hθ
  have h_step_hyp_57016 := dist_triangle4 (w.zmodZmodDef P y)
    ((((w.zmodZmodDef P y₀ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂ T • convexMeasureDef_424 (w.A.res P) I) ⊞₂
      θ • convexMeasureDef_424 (w.A.res P) I')
    ((((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2 + euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂ T • convexMeasureDef_424 (w.A.res P) I) ⊞₂ θ • convexMeasureDef_424 (w.A.res P) I')
    (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun i j μ => min (a P i j μ) θ) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F o i.1) i.2) ⊞₂
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun i j μ => a P i j μ - θ) (fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs930.rho w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := h_step_hyp_57016.trans (add_le_add (add_le_add h_step_hyp_58940 h2) h3)
  have core_arithmetic_eq_lem_23628 := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact core_arithmetic_eq_lem_23628.trans hfin

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs382
