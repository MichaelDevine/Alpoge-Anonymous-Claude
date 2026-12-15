import Proofs.CoreArithmetic.WittSubspaceNs334CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs2226TensorLiouvilleLt

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs340
variable {A : ConvexMeasureReductionNs} {k : ℕ}

theorem core_arithmetic_ne_of_prime_lem (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 e) (E.polynomialRingsDef_1168 e) ≠ ⊤ := by
  have sum := A.dg.summable (WittSubspaceNs806.ev 0 e) (E.polynomialRingsDef_1168 e) (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_le_of_prime_lem_16 (primeDef_116 : WittSubspaceNs334.CoreArithmeticNs2316) (E : A.B.WittSubspaceNs624 k) {s u : A.CoreArithmeticNs16} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.MatrixLinearNs2764 (0, 1)) (h1 : E.MatrixLinearNs2764 ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.IsCoreArithmeticNePred24 ℓ (u ^ G) ((E.convex_measure_eq_lem_120 (0, 1)).step a) ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      WittSubspaceNs334.sumPrimeDef_2 A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.IsCoreArithmeticNePred24 ℓ (u ^ G) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
    ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 h0 ▸ E.convex_measure_eq_lem_882 h0.1
  have hI1 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((s : A.F), 1)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 h1 ▸ E.convex_measure_eq_lem_882 h1.1
  have h_le_hyp_10348 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.PolynomialRingsNs1248)).image (fun j : ℕ => (E.PolynomialRingsNs1248 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.PolynomialRingsNs1248 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.PolynomialRingsNs1248 : ℝ) := by exact_mod_cast h
      have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.convex_measure_eq_lem_120 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.convex_measure_eq_lem_120 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.PolynomialRingsNs1248 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, CoreArithmeticNs2482.IsCoreArithmeticNePred24, e0, e1]
      rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.PolynomialRingsNs1248 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.PolynomialRingsNs1248 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.PolynomialRingsNs1248 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.convex_measure_eq_lem_120 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, CoreArithmeticNs2482.IsCoreArithmeticNePred24, e0]
      rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 (((A.B.IsPolynomialRingsExistsPred102 ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have core_arithmetic_prop_lem_2620 : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      f ((E.PolynomialRingsNs1248 : ℤ) - j) ≤ (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))).toReal := by
    intro j _
    have core_arithmetic_exists_lem_630 := primeDef_116 A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, CoreArithmeticNs2482.IsCoreArithmeticNePred24]
    push_cast
    exact ENNReal.toReal_mono (core_arithmetic_ne_of_prime_lem E ℓ (j + 1)) core_arithmetic_exists_lem_630
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), f ((E.PolynomialRingsNs1248 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))).toReal :=
        Finset.sum_le_sum core_arithmetic_prop_lem_2620
    _ = WittSubspaceNs334.sumPrimeDef_2 A E ℓ := rfl

theorem log_abs_le_lem_158 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ logDef_84 2000 k R H := by
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logDef_84
  push_cast at diff_on_diff_exists_lem_8 hsq ⊢
  nlinarith [mul_nonneg hsq diff_on_diff_exists_lem_8]

end CoreArithmeticNs340

open CoreArithmeticNs340 in
theorem core_arithmetic_eq_lem_586 (h_step_hyp_6654 : WittSubspaceNs334.CombinatoricsGraphNs806) (primeDef_116 : WittSubspaceNs334.CoreArithmeticNs2316) : IsPrimeSumExistsPred := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.MatrixLinearNs2764 (0, 1) := by
    have h := CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.MatrixLinearNs2764 ((s : A.F), 1) := CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C hsN
  have h_step_hyp_13264 : C.convex_measure_eq_lem_120 0 = C.E.convex_measure_eq_lem_120 (0, 1) := by simp [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120]
  have h_eq_hyp_1778 : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  set WittSubspaceNs134 : ℝ := ∑ v, A.D (z v) - A.D (C.convex_measure_eq_lem_120 0) + logDef_84 2000 k R H with h_step_hyp_47116
  set f : ℤ → ℝ := fun a => A.B.logPrimeSumDef_12 q (u ^ G) ((C.convex_measure_eq_lem_120 0).step a) ((C.convex_measure_eq_lem_120 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ WittSubspaceNs134 := by
    classical
    set S := (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_step_hyp_6654 A C.E h0 S
    rw [h_eq_hyp_1778, C.convex_measure_eq_lem_4866] at hT
    simp only [C.convexMeasureDef_462] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.IsCoreArithmeticNePred24 ℓ (u ^ G) ((C.E.convex_measure_eq_lem_120 (0, 1)).step a)
            ((C.E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, CoreArithmeticNs2482.logPrimeSumDef_12, Finset.mul_sum, ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * WittSubspaceNs334.sumPrimeDef_2 A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_le_of_prime_lem_16 primeDef_116 C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, WittSubspaceNs334.sumPrimeDef_2 A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ WittSubspaceNs134 := by
          rw [h_step_hyp_47116, h_step_hyp_13264]
          linarith [log_abs_le_lem_158 k R H]
  have coeff_ne_zero_of_val_lem : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le coeff_ne_zero_of_val_lem (f := fun a => (L : ℝ) * f a)
    (g := fun _ => WittSubspaceNs134) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
