import Proofs.CombinatoricsGraph.CoreArithmeticNs2618SumMem108
import Proofs.WittSubspace.CoreArithmeticNs2618WittSubspaceLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

private theorem sum_le_of_prime_lem_2 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.MatrixLinearNs2764 (0, 1))
    (hs' : E.MatrixLinearNs2764 ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ ((G : ℝ) * u.factorization ℓ) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
      ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ := by
  set f : ℤ → ℝ := fun a => CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.convex_measure_eq_lem_120 (0, 1)).step a) ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 := by
    have h := E.toData2.convex_measure_eq_lem_882 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.convex_measure_ne_zero_lem_170 h₀] at h
  have hI₁ : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((s : ℚ), 1)) E.PolynomialRingsNs1248 := by
    have h := E.toData2.convex_measure_eq_lem_882 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData2.convex_measure_ne_zero_lem_170 hs'] at h
  have h_le_hyp_10348 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.PolynomialRingsNs1248)).image fun j : ℕ => (E.PolynomialRingsNs1248 : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.PolynomialRingsNs1248 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.PolynomialRingsNs1248 : ℝ) := by exact_mod_cast h
      have e₀ : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.convex_measure_eq_lem_120 (0, 1)).anti hc)
      have e₁ : (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, CoreArithmeticNs3746.coreArithmeticDef_2672, e₀,         e₁, Closed2.coreArithmeticDef_804]
      rw [(A.pl ℓ).T.convex_measure_eq_zero_lem_766 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.PolynomialRingsNs1248 : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.PolynomialRingsNs1248 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.PolynomialRingsNs1248 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.convex_measure_eq_lem_120 (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.convex_measure_eq_lem_120 (0, 1)).anti hc)
      simp only [hf, CoreArithmeticNs3746.coreArithmeticDef_2672, e₀, MatrixLinearNs110.matrix_eq_lem_1346]
      rw [(A.pl ℓ).T.convex_measure_eq_zero_lem_766 bot_le, ENNReal.toReal_zero]
  have core_arithmetic_prop_lem_2620 : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      f ((E.PolynomialRingsNs1248 : ℤ) - j) ≤ A.matrixMatrixPrimeDef_2 ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
    intro j _
    have h := padic_val_le_of_prime_lem_4 E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, CoreArithmeticNs3746.coreArithmeticDef_2672, MatrixLinearNs110.matrix_ne_lem_22]
    push_cast
    exact ENNReal.toReal_mono
      (MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), f ((E.PolynomialRingsNs1248 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ := Finset.sum_le_sum core_arithmetic_prop_lem_2620

theorem witt_subspace_eq_lem_2098 : IsCoreArithmeticExistsPred120 := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => CoreArithmeticNs2860.logSumDef_28 A u G ((E.convex_measure_eq_lem_120 (0, 1)).step a)
    ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ logSumDef_8 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            CoreArithmeticNs3746.coreArithmeticDef_2672 ℓ ((G : ℝ) * u.factorization ℓ) ((E.convex_measure_eq_lem_120 (0, 1)).step a)
              ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, CoreArithmeticNs2860.logSumDef_28, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 u, WittSubspaceNs806.IsPrimeSumPrimeLePred E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (sum_le_of_prime_lem_2 d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ logSumDef_8 d E := log_sum_le_of_prime_lem_12 d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => logSumDef_8 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end ExplicitBounds.CoreArithmeticNs2618
