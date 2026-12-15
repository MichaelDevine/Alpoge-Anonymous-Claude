import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEqPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem sum_le_of_prime_lem_2 (h5 : PolynomialRingsNs2338) {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.MatrixLinearNs2764 (0, 1)) (h1 : E.MatrixLinearNs2764 ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ ((G : ℝ) * u.factorization ℓ) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
      ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ := by
  set f : ℤ → ℝ := fun a => CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.convex_measure_eq_lem_120 (0, 1)).step a)
    ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 := by
    have h := E.toData2.convex_measure_eq_lem_882 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.convex_measure_ne_zero_lem_170 h0] at h
  have hI1 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((s : ℚ), 1)) E.PolynomialRingsNs1248 := by
    have h := E.toData2.convex_measure_eq_lem_882 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.convex_measure_ne_zero_lem_170 h1] at h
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
      have e1 : (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.PolynomialRingsNs1248 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, CoreArithmeticNs3746.coreArithmeticDef_2672, e0,         e1, Closed2.coreArithmeticDef_804]
      rw [(A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.PolynomialRingsNs1248 : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.PolynomialRingsNs1248 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.PolynomialRingsNs1248 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.convex_measure_eq_lem_120 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, CoreArithmeticNs3746.coreArithmeticDef_2672, e0, MatrixLinearNs110.matrix_eq_lem_1346]
      rw [(A.pl ℓ).T.convex_measure_eq_zero_lem_766 bot_le, ENNReal.toReal_zero]
  have core_arithmetic_eq_lem_15176 : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have core_arithmetic_prop_lem_2620 : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      f ((E.PolynomialRingsNs1248 : ℤ) - j) ≤ A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
    intro j _
    have h_eq_hyp_3754 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [core_arithmetic_eq_lem_15176] at h_eq_hyp_3754
    have coeff_ne_zero_of_val_lem : A.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) ≠ ⊤ :=
      MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin (j + 1)))
    simp only [hf, CoreArithmeticNs3746.coreArithmeticDef_2672, MatrixLinearNs110.matrix_ne_lem_22]
    push_cast
    exact ENNReal.toReal_mono coeff_ne_zero_of_val_lem h_eq_hyp_3754
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), f ((E.PolynomialRingsNs1248 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) :=
        Finset.sum_le_sum core_arithmetic_prop_lem_2620
    _ = WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ := rfl

theorem witt_subspace_eq_lem_146 : IsCoreArithmeticEqPred606 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => CoreArithmeticNs908.logSumDef_22 A u G ((E.convex_measure_eq_lem_120 (0, 1)).step a)
    ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ WittSubspaceNs134 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ ((G : ℝ) * u.factorization ℓ) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
              ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, CoreArithmeticNs908.logSumDef_22, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 u, Real.log ℓ * WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_le_of_prime_lem_2 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 u, WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ WittSubspaceNs134 d E := h1 A d k E h0 _
  have coeff_ne_zero_of_val_lem : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le coeff_ne_zero_of_val_lem (f := fun a => (L : ℝ) * f a)
    (g := fun _ => WittSubspaceNs134 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end Arithmetic2.E.PolynomialRingsNs34
