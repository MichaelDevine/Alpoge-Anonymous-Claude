module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart41
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Abs132
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart6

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
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_le_lem_1468 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := convex_measure_eq_lem_7224 (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := convex_measure_eq_lem_7224 ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := convex_measure_eq_lem_7224 (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := convex_measure_eq_lem_7224 u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.split {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n q) (hq' : w.ArtinGaloisNs1154 ω S n q')
    (h_step_hyp_62604 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    {β : L ≃ₐ[ℚ] L} (h : w.ConvexMeasureNs74 ω S n a β q B e) :
    w.ConvexMeasureNs74 ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ)) β
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_of_matrix_lem_2
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have h_eq_hyp_2368 : 0 ≤ tau_2 S := by unfold tau_2; positivity
  have h_le_hyp_1150 : tau_2 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold tau_2
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have h_le_hyp_5836 : S * tau_2 S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * tau_2 S = S⁻¹ ^ 19 := by unfold tau_2; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have h_le_hyp_2432 : tau_2 S ≤ S * tau_2 S := le_mul_of_one_le_left h_eq_hyp_2368 (by linarith)
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_eq_hyp_4346, h_step_hyp_47868, h_step_hyp_5958, hXI, hIX⟩ := MatrixLinearNs30.disjoint_exists_lem_26 (D := w.D) q q'
  have h_step_hyp_21332 : MatrixLinearNs1134 Z := (convex_measure_iff_lem_102.1 h_eq_hyp_4346).1
  have h_det_hyp_82 : MatrixLinearNs1134 X' := (convex_measure_iff_lem_102.1 h_eq_hyp_4346).2.1
  have hst' := AnalyticZeroFree.MatrixLinearNs30.convex_measure_eq_of_prime_card_lem_6 ha hσ θ
  have h_step_hyp_10744 : w.ArtinGaloisNs1154 ω S n (Sum.elim q q') := fun x => by
    cases x with
    | inl α => exact hq α
    | inr α => exact hq' α
  refine CombinatoricsGraphNs232.artin_galois_prop_of_prime_lem_20 hst' hω (X := fun γ o => MatrixLinearNs30.absDef_132 Z X' γ o) (MatrixLinearNs30.convex_measure_eq_lem_4756 h_eq_hyp_4346) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_sum_hyp_138, h_mem_hyp_2154⟩ :=
    h (fun α o => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Z o α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X' o α))) (MatrixLinearNs30.convex_measure_eq_lem_4724 (w.matrix_linear_eq_of_mvpoly_poly_lem β) h_eq_hyp_4346)
  have h_mem_hyp_2262 := MatrixLinearNs30.log_card_le_lem_30 h_step_hyp_21332 hS0.le (fun α => (hq α).1) hcard
  have h_cont_hyp_184 := MatrixLinearNs30.log_card_le_lem_30 h_det_hyp_82 hS0.le (fun α => (hq' α).1) hcard
  have h_prod_mem_hyp_26 : H (IsPrimeLePred116 I) ≤ S ^ 2 := (log_card_sum_le_lem_82 h_step_hyp_21332.1 h_step_hyp_5958).trans h_mem_hyp_2262.1
  have h_step_hyp_61202 : H (IsPrimeLePred116 I') ≤ S ^ 2 := (log_card_sum_le_lem_82 h_det_hyp_82.1 hIX).trans h_cont_hyp_184.1
  obtain ⟨y, hy, h_step_hyp_56812⟩ := w.artin_galois_exists_lem_558 hreg hy₀ hB h_step_hyp_21332.1 h_det_hyp_82.1 h_mem_hyp_2262.1 h_cont_hyp_184.1 h_prod_mem_hyp_26 h_step_hyp_61202 hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → towerBound → ZMod ((P : ℕ) ^ n),
      w.CombinatoricsGraphNs150 P n (4 * tau_2 S) E (fun γ => w.artinGaloisDef_1058 β (MatrixLinearNs30.absDef_132 Z X' γ)) ∧
      (dist (w.zmodZmodDef P y) ((((w.zmodZmodDef P y₀ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂
          T • convexMeasureDef_424 (w.A.res P) I) ⊞₂ θ • convexMeasureDef_424 (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    have h_step_hyp_8564 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
    have hrd : ∀ x : 𝓞 L, w.matrix_linear_exists_lem_470 P n x = w.prime_zmod_mem_fld P hSp n x := fun x => w.matrix_eq_lem_658 hSp n x
    have hρ : ∃ j, IsUnit (w.prime_zmod_mem_fld P hSp n (w.matrix_linear_eq_of_mvpoly_poly_lem β j)) := by
      obtain ⟨j, hj⟩ := w.artin_galois_exists_of_prime_zmod_lem hSp β n
      exact ⟨j, by rwa [hrd] at hj⟩
    have h_step_hyp_3838 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have h_step_hyp_40538 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have h_step_hyp_34028 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ tau_2 S / 4 := fun α =>
      AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_3582 hS0 (Nat.cast_nonneg _) (h_step_hyp_3838 α)
    have h_eq_hyp_74 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ tau_2 S / 4 := fun α =>
      AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_3582 hS0 (Nat.cast_nonneg _) (h_step_hyp_40538 α)
    have h_card_le_hyp_322 : ∀ α, (q' α : ℝ) / q α ≤ tau_2 S := fun α =>
      AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_2016 hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (h_step_hyp_62604 α)
    have h_eq_hyp_636 : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * tau_2 S := fun α => by
      rw [mul_div_assoc]
      exact mul_le_mul hD (h_card_le_hyp_322 α) (by positivity) hS0.le
    obtain ⟨Θ, witt_fld, _, _, _, _, _, _, dec, matrix_linear_eq_zero_lem_1628, F, F', Q, Q', hinj, h_inj_hyp_128, h_exists_hyp_268, h_step_hyp_51786, hU, h_ne_hyp_228, h_eq_hyp_9686⟩ :=
      MatrixLinearNs30.convex_measure_exists_of_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.prime_zmod_mem_fld P hSp n) hρ h_eq_hyp_4346
        (fun α => AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_388 h_le_hyp_1344 (h_step_hyp_3838 α)) (fun α => AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_388 h_le_hyp_1344 (h_step_hyp_40538 α))
    have h_step_hyp_4904 := MatrixLinearNs30.convex_measure_prop_of_zmod_lem_56 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.prime_zmod_mem_fld P hSp n) h_exists_hyp_268 h_step_hyp_51786 hU h_ne_hyp_228 h_eq_hyp_9686 (t := 4 * tau_2 S)
      (fun α => (h_step_hyp_34028 α).trans (by linarith)) (fun α => (h_eq_hyp_74 α).trans (by linarith))
    have h_ne_zero_hyp_1642 : w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ)
        (fun γ => w.artinGaloisDef_1058 β (MatrixLinearNs30.absDef_132 Z X' γ)) :=
      ⟨h_step_hyp_4904.1, fun γ => by simpa only [hrd] using h_step_hyp_4904.2 γ⟩
    refine ⟨_, h_ne_zero_hyp_1642, fun h_step_hyp_58940 => ?_⟩
    obtain ⟨-, -, htP⟩ := artin_galois_prop_lem_3100 w (β := β) (by linarith) hω ha hq
      (X := fun α o => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Z o α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X' o α))) (MatrixLinearNs30.convex_measure_eq_lem_4724 (w.matrix_linear_eq_of_mvpoly_poly_lem β) h_eq_hyp_4346)
    obtain ⟨h_step_hyp_53200, h_mem_hyp_2890, h_step_hyp_63368, E'', h_step_hyp_398⟩ := htP P hP
    obtain ⟨artin_galois_eq_lem_9628, h_step_hyp_31070⟩ := MatrixLinearNs30.convex_measure_prop_of_zmod_lem_104 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.prime_zmod_mem_fld P hSp n) h_exists_hyp_268 h_step_hyp_51786 h_eq_hyp_4346 hU h_ne_hyp_228 h_eq_hyp_9686
    have h_step_hyp_18686 : ∀ α, card_abs_prod_le_lem (fun o => F o α + F' o α ≠
        w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Z o α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X' o α))))) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q α + (((P : ℕ) ^ n : ℕ) : ℝ) / q' α +
          (Fintype.card w.D : ℝ) * q' α / q α := fun α => by
      simpa only [hrd] using h_step_hyp_31070 α
    have h_log_le_hyp_12 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have h_le_hyp_8318 : ∀ t h : ℝ, 0 ≤ artinGaloisDef_72 t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have h_step_hyp_51768 : ∀ α, card_abs_prod_le_lem (fun o => E'' α o ≠ F o α + F' o α) ≤
          tau_2 S + (tau_2 S / 4 + tau_2 S / 4 + S * tau_2 S) :=
        fun α => (AnalyticZeroFree.MatrixLinearNs30.convex_measure_ne_lem_72 (E'' α)
          (fun o => w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (Z o α) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X' o α)))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (h_step_hyp_398.2 α) ((h_step_hyp_18686 α).trans (by linarith [h_step_hyp_34028 α, h_eq_hyp_74 α, h_eq_hyp_636 α])))
      have h_norm_le_hyp_172 := w.combinatoricsGraphDef_32.log_card_le_of_prime_zmod_lem P h_step_hyp_53200 h_mem_hyp_2890 h_step_hyp_398.1 artin_galois_eq_lem_9628 (by positivity)
        (by linarith) h_step_hyp_51768
      have h_step_hyp_61312 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E'') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α o => F o α + F' o α)) ≤
          S⁻¹ ^ 4 := by
        refine h_norm_le_hyp_172.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (h_le_hyp_8318 _ _)).trans ?_)
        exact CoreArithmeticNs1528.core_arithmetic_le_lem_3114 h_le_hyp_1344 (by positivity) (by linarith) h_log_le_hyp_12 h_step_hyp_63368
      calc dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E'') +
              dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E'') (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α o => F o α + F' o α)) :=
            dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_mem_hyp_2154 P hP E'' h_step_hyp_398) h_step_hyp_61312
    have h_eq_hyp_1298 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F Q) := (convex_measure_iff_lem_102.1 hU).1
    have h_step_hyp_20852 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F' Q') := (convex_measure_iff_lem_102.1 hU).2.1
    have h_step_hyp_50310 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_step_hyp_34028 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact AnalyticZeroFree.MatrixLinearNs30.core_arithmetic_le_lem_6046 h_le_hyp_1344 (Nat.cast_nonneg _) hcard)
    have h_sum_hyp_64 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_eq_hyp_74 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact AnalyticZeroFree.MatrixLinearNs30.core_arithmetic_le_lem_6046 h_le_hyp_1344 (Nat.cast_nonneg _) hcard)
    have h_mem_hyp_3180 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h_log_hyp_482 : 0 ≤ Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 w.D (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have h_log_le_hyp_704 : 0 ≤ Real.log (Fintype.card ((α : σ) → convexMeasureDef_696 w.D (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' Z) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (mvpoly_poly_eq_lem_28 F Q)) ≤ S⁻¹ ^ 6 :=
      (MatrixLinearNs30.sum_le_of_inj_lem_16 _ h_step_hyp_21332 hinj h_eq_hyp_1298 h_ne_hyp_228 (h_step_hyp_50310.trans h_mem_hyp_3180)).trans
        (AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_3546 h_le_hyp_1344 (Finset.sum_nonneg fun α _ => by positivity) h_step_hyp_50310 h_log_hyp_482 h_mem_hyp_2262.2)
    have val_fld_128 : dist (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' X') (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (mvpoly_poly_eq_lem_28 F' Q')) ≤ S⁻¹ ^ 6 :=
      (MatrixLinearNs30.sum_le_of_inj_lem_16 _ h_det_hyp_82 h_inj_hyp_128 h_step_hyp_20852 h_eq_hyp_9686 (h_sum_hyp_64.trans h_mem_hyp_3180)).trans
        (AnalyticZeroFree.MatrixLinearNs30.convex_measure_le_lem_3546 h_le_hyp_1344 (Finset.sum_nonneg fun α _ => by positivity) h_sum_hyp_64 h_log_le_hyp_704 h_cont_hyp_184.2)
    have h_le_hyp_6890 : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact h_mem_hyp_2890 α i μ
    have h3 := w.combinatoricsGraphDef_32.convex_measure_prop_of_prime_disjoint_lem_2 P h_step_hyp_8564 (θ := θ) h_step_hyp_53200 (fun α μ => h_le_hyp_6890 α 0 μ) h_le_hyp_6890 hd h_step_hyp_21332.1 h_det_hyp_82.1 h_step_hyp_47868 h_step_hyp_5958 hXI hIX
      hU hη val_fld_128
      (f := fun α z => w.prime_zmod_mem_fld P hSp n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (z α)))
      (f' := fun α z => w.prime_zmod_mem_fld P hSp n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (z α))) (τ' := tau_2 S / 4) (by positivity)
      (by linarith)
      (fun α => (MatrixLinearNs30.convex_measure_ne_of_zmod_lem_8 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.prime_zmod_mem_fld P hSp n) h_exists_hyp_268 h_ne_hyp_228 α).trans (h_step_hyp_34028 α))
      (fun α => (MatrixLinearNs30.convex_measure_ne_of_zmod_lem_8 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (w.prime_zmod_mem_fld P hSp n) h_step_hyp_51786 h_eq_hyp_9686 α).trans (h_eq_hyp_74 α))
    have h4 : 4 * S * Fintype.card σ * artinGaloisDef_72 (2 * (tau_2 S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (h_le_hyp_8318 _ _)).trans ?_
      exact convex_measure_le_lem_1186 h_le_hyp_1344 (by positivity) (by linarith) h_log_le_hyp_12 h_step_hyp_63368
    have hsplit : w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ) =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_238 w.combinatoricsGraphDef_32 P h_step_hyp_8564 (hst'.1 P hP).1 h_step_hyp_4904.1
    rw [hsplit]
    have h2 := convex_measure_le_lem_1468 (w.zmodZmodDef P y₀) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α o => F o α + F' o α))
      (θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') (T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) (T • convexMeasureDef_424 (w.A.res P) I) (θ • convexMeasureDef_424 (w.A.res P) I')
    have hfin := AnalyticZeroFree.MatrixLinearNs30.core_arithmetic_le_lem_4212 (f := f₀ P) h_le_hyp_1344 θ.2 hθ
    have h_step_hyp_57016 := dist_triangle4 (w.zmodZmodDef P y)
      ((((w.zmodZmodDef P y₀ ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂ T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂ T • convexMeasureDef_424 (w.A.res P) I) ⊞₂
        θ • convexMeasureDef_424 (w.A.res P) I')
      ((((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) X') ⊞₂
        T • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ⊞₂ T • convexMeasureDef_424 (w.A.res P) I) ⊞₂ θ • convexMeasureDef_424 (w.A.res P) I')
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := h_step_hyp_57016.trans (add_le_add (add_le_add h_step_hyp_58940 h2) h3)
    have core_arithmetic_eq_lem_23628 := h5.trans (add_le_add (add_le_add le_rfl h1)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact core_arithmetic_eq_lem_23628.trans hfin
  choose! E hE polynomial_rings_eq_lem_148 using key
  refine w.convex_measure_prop_of_prime_sum_lem_2 hreg (artin_galois_prop_lem_3100 w (by linarith) hω hst' h_step_hyp_10744 (MatrixLinearNs30.convex_measure_eq_lem_4756 h_eq_hyp_4346)) hy le_rfl E hE
    hf₀ (by linarith) h_sum_hyp_138 ?_
  exact ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_56812 le_rfl fun P hP hg => polynomial_rings_eq_lem_148 P hP hg

end AnalyticZeroFree.Field.Quantitative
