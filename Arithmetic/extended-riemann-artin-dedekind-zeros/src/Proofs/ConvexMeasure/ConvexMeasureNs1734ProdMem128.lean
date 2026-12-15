module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810LogAbsSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem prod_mem_lem_128 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (v : Fin k) :
    F.matrix_linear_eq_lem_10600 v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  simp [CoreArithmeticNs1810.WittSubspaceNs1028.matrix_linear_eq_lem_10600, CoreArithmeticNs1810.WittSubspaceNs1028.polyProdDef_6, Polynomial.eval_prod]

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (v : Fin k) : F.matrix_linear_eq_lem_10600 v ≠ 0 := by
  rw [prod_mem_lem_128]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem log_le_lem_232 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (v : Fin k) : 0 ≤ F.MatrixLinearNs596 v := by
  unfold CoreArithmeticNs1810.WittSubspaceNs1028.MatrixLinearNs596
  apply Real.log_nonneg
  have h := polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 F v
  have : (1 : ℤ) ≤ |F.matrix_linear_eq_lem_10600 v| := Int.one_le_abs h
  exact_mod_cast this

theorem exp_le_lem_62 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (H : ℕ) (hH : 1 ≤ H)
    (coreArithmeticDef_2740 : ∀ v, |F.node v| ≤ H) (v : Fin k) : F.MatrixLinearNs596 v ≤ k * Real.log (2 * H) := by
  have hL : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith)
  unfold CoreArithmeticNs1810.WittSubspaceNs1028.MatrixLinearNs596
  rw [prod_mem_lem_128]
  push_cast
  rw [Finset.abs_prod, Real.log_prod]
  · calc ∑ w ∈ Finset.univ.erase v, Real.log |(F.node v : ℝ) - F.node w|
        ≤ ∑ w ∈ Finset.univ.erase v, Real.log (2 * H) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have coeff_ne_zero_of_val_lem : (F.node v : ℝ) - F.node w ≠ 0 := by
            have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h =>
              (Finset.ne_of_mem_erase hw) (F.inj h).symm
            exact_mod_cast this
          apply Real.log_le_log (abs_pos.mpr coeff_ne_zero_of_val_lem)
          have h1 : |(F.node v : ℝ)| ≤ H := by exact_mod_cast coreArithmeticDef_2740 v
          have h2 : |(F.node w : ℝ)| ≤ H := by exact_mod_cast coreArithmeticDef_2740 w
          calc |(F.node v : ℝ) - F.node w| ≤ |(F.node v : ℝ)| + |(F.node w : ℝ)| := abs_sub _ _
            _ ≤ 2 * H := by linarith
      _ = ((Finset.univ.erase v).card : ℝ) * Real.log (2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * Real.log (2 * H) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have : (Finset.univ.erase v).card ≤ k := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          exact_mod_cast this
  · intro w hw
    have : F.node v - F.node w ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm
    exact abs_ne_zero.mpr (by exact_mod_cast this)

theorem log_sum_le_of_abs_lem {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (H : ℕ) (hH : 1 ≤ H)
    (coreArithmeticDef_2740 : ∀ v, |F.node v| ≤ H) : ∑ v, F.MatrixLinearNs596 v ≤ k ^ 2 * Real.log (2 * H) := by
  calc ∑ v, F.MatrixLinearNs596 v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
        Finset.sum_le_sum fun v _ => exp_le_lem_62 F H hH coreArithmeticDef_2740 v
    _ = k ^ 2 * Real.log (2 * H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem convex_measure_le_of_prime_lem_26 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (v : Fin k) (ℓ : Nat.Primes) :
    0 ≤ F.padicValLogPrimeDef_2 v ℓ := by
  unfold CoreArithmeticNs1810.WittSubspaceNs1028.padicValLogPrimeDef_2
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem sum_mem_lem_176 {A : MatrixLinearNs110} {k : ℕ} (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (v : Fin k) :
    ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs, F.padicValLogPrimeDef_2 v ℓ = F.MatrixLinearNs596 v := by
  set n := (F.matrix_linear_eq_lem_10600 v).natAbs with hn
  have habs : |(F.matrix_linear_eq_lem_10600 v : ℝ)| = (n : ℝ) := by rw [hn, Nat.cast_natAbs, Int.cast_abs]
  unfold CoreArithmeticNs1810.WittSubspaceNs1028.MatrixLinearNs596
  rw [habs, Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
      = ∑ p ∈ n.primeFactors.filter Nat.Prime, (n.factorization p : ℝ) * Real.log p := by
        rw [Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp]
    _ = ∑ p ∈ (n.primeFactors.subtype Nat.Prime).map (Function.Embedding.subtype _),
          (n.factorization p : ℝ) * Real.log p := by rw [Finset.subtype_map]
    _ = ∑ ℓ ∈ n.primeFactors.subtype Nat.Prime, (n.factorization ℓ : ℝ) * Real.log ℓ :=
        Finset.sum_map _ _ _
    _ = _ := Finset.sum_congr rfl fun ℓ _ => by
        unfold CoreArithmeticNs1810.WittSubspaceNs1028.padicValLogPrimeDef_2
        rw [Nat.factorization_def _ ℓ.2]
        rfl

theorem convex_measure_le_of_prime_zmod_lem_10 {k' : ℕ} {A : MatrixLinearNs110} (D' : ConvexMeasureNs2026.Data2 A.M k') (ℓ : Nat.Primes) (x : ZMod ℓ) (q : ℕ) :
    0 ≤ AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 x q := by
  unfold AnalyticZeroFree.CoreArithmeticNs28
  exact MeasureTheory.integral_nonneg fun a => AnalyticZeroFree.val_eq_zero_lem_16 ℓ (D'.matrixLinearDef_38.deg a) x q

theorem prime_abs_sum_ne_zero_lem : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (F : CoreArithmeticNs1810.WittSubspaceNs1028 A k) (a H k' : ℕ)
    (D' : ConvexMeasureNs2026.Data2 A.M k') (b : ℕ) (err mvpoly_poly_tot_deg_le_lem_236 : ℝ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.MatrixLinearNs1918 →
    (∀ v, D'.MatrixLinearNs2764 (matrixMatrixDef_62 (F.E.g v))) → 0 ≤ mvpoly_poly_tot_deg_le_lem_236 → 0 ≤ err →
    (∀ v, dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v))) ≤ mvpoly_poly_tot_deg_le_lem_236) →
    (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 v q ≤ err) →
    ∃ w : Fin k, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤
      ∑ v, d.D (F.E.z v) + Real.log a * F.CoreArithmeticNs3758 +
        12 * F.MatrixLinearNs1918 * k ^ 2 * Real.log (2 * H) * (2 * mvpoly_poly_tot_deg_le_lem_236 + b) +
        4 * F.MatrixLinearNs1918 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) +
        C * k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
        C * k ^ 2 * (2 * F.MatrixLinearNs1918 : ℕ) * Real.log (2 * a * H * k * (2 * F.MatrixLinearNs1918 : ℕ)) := by
  obtain ⟨C, hC⟩ := CoreArithmeticNs1810.WittSubspaceNs1028.log_abs_sum_ne_zero_lem
  refine ⟨C, ?_⟩
  intro A d k F a H k' D' b err mvpoly_poly_tot_deg_le_lem_236 ha hH coreArithmeticDef_2740 hu hk' hb h_step_hyp_29220 hoff h_norm_lt_hyp_44 h_sum_hyp_8 hdist h_step_hyp_30152
  have h_eq_hyp_8354 := hC A d k F a H k' D' b ha hH coreArithmeticDef_2740 hu hk' hb h_step_hyp_29220 hoff
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by
    have := F.two_le
    exact_mod_cast (by omega : 0 < k)
  obtain ⟨w, -, hw⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun w => d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))))
    (g := fun _ => (1 / k : ℝ) * ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))))
    ⟨⟨0, by have := F.two_le; omega⟩, Finset.mem_univ _⟩
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel core_arithmetic_exists_lem_758.ne', one_mul])
  have hw' : d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤ (1 / k : ℝ) * ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) := hw
  refine ⟨w, ?_⟩
  have hS := log_sum_le_of_abs_lem F H hH coreArithmeticDef_2740
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hA : 6 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ v, F.MatrixLinearNs596 v *
      (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v))) + b) ≤
      12 * F.MatrixLinearNs1918 * k ^ 2 * Real.log (2 * H) * (2 * mvpoly_poly_tot_deg_le_lem_236 + b) := by
    have h1 : ∑ v, F.MatrixLinearNs596 v *
        (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v))) + b) ≤
        (∑ v, F.MatrixLinearNs596 v) * (2 * mvpoly_poly_tot_deg_le_lem_236 + b) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by linarith [hdist v]) (log_le_lem_232 F v)
    have h2 : (∑ v, F.MatrixLinearNs596 v) * (2 * mvpoly_poly_tot_deg_le_lem_236 + b) ≤ (k ^ 2 * Real.log (2 * H)) * (2 * mvpoly_poly_tot_deg_le_lem_236 + b) :=
      mul_le_mul_of_nonneg_right hS (by linarith)
    have hR : (0 : ℝ) ≤ 6 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) := by positivity
    calc _ ≤ 6 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ((k ^ 2 * Real.log (2 * H)) * (2 * mvpoly_poly_tot_deg_le_lem_236 + b)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hR
      _ = _ := by push_cast; ring
  have hB : 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
      F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 (F.node v : ZMod ℓ) b ≤
      4 * F.MatrixLinearNs1918 * k ^ 2 * Real.log (2 * H) * err / ((k' : ℝ) * b) := by
    have h1 : ∀ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
        F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 (F.node v : ZMod ℓ) b ≤ F.MatrixLinearNs596 v * err := by
      intro v
      rw [← sum_mem_lem_176 F v, Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (convex_measure_le_of_prime_lem_26 F v ℓ)
      exact le_trans (Finset.single_le_sum (f := fun x => AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 x b)
        (fun x _ => convex_measure_le_of_prime_zmod_lem_10 D' ℓ x b) (Finset.mem_univ (F.node v : ZMod ℓ))) (h_step_hyp_30152 ℓ b)
    have h2 : ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
        F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 (F.node v : ZMod ℓ) b ≤ (k ^ 2 * Real.log (2 * H)) * err :=
      calc _ ≤ ∑ v, F.MatrixLinearNs596 v * err := Finset.sum_le_sum fun v _ => h1 v
        _ = (∑ v, F.MatrixLinearNs596 v) * err := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hS h_sum_hyp_8
    have hc : (0 : ℝ) ≤ 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) / ((k' : ℝ) * b) := by positivity
    calc _ ≤ 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) / ((k' : ℝ) * b) * ((k ^ 2 * Real.log (2 * H)) * err) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by push_cast; ring
  linarith [h_eq_hyp_8354, hw', hA, hB]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
