module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.WittSubspace.CoreArithmeticNs1810MatrixEq846
public import Proofs.WittSubspace.CoreArithmeticNs1810PolynomialRingsNe
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 (v : Fin k) : F.matrix_linear_eq_lem_10600 v ≠ 0 := by
  unfold matrix_linear_eq_lem_10600 polyProdDef_6
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem padic_val_log_sum_mem_lem_2 (v : Fin k) :
    F.MatrixLinearNs596 v = ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) := by
  have hu : (F.matrix_linear_eq_lem_10600 v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 v)
  have h := CoreArithmeticNs1568.padic_val_log_sum_mem_lem_8 hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.matrix_linear_eq_lem_10600 v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [MatrixLinearNs596, h, Nat.cast_natAbs, Int.cast_abs]

theorem padic_val_eq_zero_of_prime_lem_2 {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs) : padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) = 0 := by
  have hu : (F.matrix_linear_eq_lem_10600 v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 v)
  rw [CoreArithmeticNs1568.coprime_disjoint_iff_of_prime_lem hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem witt_subspace_le_lem_374 (b : ℕ) (B : ℕ → MatrixLinearNs1896 A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta matrixDef_506
  exact sub_nonneg.mpr (ConvexMeasureNs826.core_arithmetic_le_lem_1328 inf_le_left)

theorem matrix_linear_eq_lem_3304 : A.ConvexMeasureNs104 F.S :=
  MatrixLinearNs110.convex_measure_prop_lem_1702 fun v => by
    unfold ConvexMeasureNs2026.matrixDef_52
    exact MatrixLinearNs110.matrix_linear_prop_lem_1896 fun i => (F.E.fin v).2 _

theorem padic_val_sum_le_of_prime_lem (d : ConvexMeasureNs62 A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918)
    {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) :
    1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) ≤
      A.matrixMatrixPrimeDef_2 ℓ F.MatrixLinearNs16 F.S + ∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v +
        ∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.padic_val_sum_le_of_prime_lem_4 ℓ hb h_step_hyp_29220 hB hfin
  have h2 := F.sum_le_of_prime_lem_46 ℓ hb h_step_hyp_29220 hB hfin
  have coeff_ne_zero_of_val_lem : A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 F.S ≠ ⊤ := MatrixLinearNs110.log_ne_zero_of_matrix_lem (ℓ := ℓ) (d.summable F.MatrixLinearNs16 F.S F.matrix_linear_eq_lem_3304)
  have he : ∀ v, 0 ≤ F.padicValMatrixPrimeDef ℓ v := fun v => by unfold padicValMatrixPrimeDef; positivity
  have polynomial_rings_eq_lem_496 : 0 ≤ ∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.witt_subspace_le_lem_374 b B v)
  have hc0 : 0 ≤ ∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => AnalyticZeroFree.val_eq_zero_lem_16 ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal coeff_ne_zero_of_val_lem, ← ENNReal.ofReal_add ENNReal.toReal_nonneg polynomial_rings_eq_lem_496,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg polynomial_rings_eq_lem_496) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg polynomial_rings_eq_lem_496) hc0)] at h3
  rw [MatrixLinearNs110.matrix_ne_lem_22 (ℓ := ℓ)]
  exact h3

theorem sum_zmod_le_lem_10 (d : ConvexMeasureNs62 A) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918) {B : ℕ → MatrixLinearNs1896 A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) :
    1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, F.MatrixLinearNs596 v - 2 * (2 * F.MatrixLinearNs1918 : ℕ) * ∑ v, F.MatrixLinearNs596 v * F.delta b B v -
        2 * (2 * F.MatrixLinearNs1918 : ℕ) * ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
          F.padicValLogPrimeDef_2 v ℓ * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.tau_2 F.MatrixLinearNs16 F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs
  have hsub : ∀ v, CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs) (Finset.mem_univ v)
  have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B -
      2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b)
  have matrix_linear_exists_lem_288 : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) -
      ∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v -
      ∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B) * (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) -
        Real.log ℓ * (F.padicValMatrixPrimeDef ℓ v * F.delta b B v) -
        Real.log ℓ * (F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, padicValMatrixPrimeDef]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.padic_val_eq_zero_of_prime_lem_2 hℓ]
    simp
  have coreArithmeticDef_2740 : ∀ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) * G v ℓ =
      1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * F.MatrixLinearNs596 v - 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * (F.MatrixLinearNs596 v * F.delta b B v) -
        2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
          F.padicValLogPrimeDef_2 v ℓ * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) * G v ℓ =
        (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B - 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) -
        2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) *
          (F.padicValLogPrimeDef_2 v ℓ * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, padicValLogPrimeDef_2]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.padic_val_log_sum_mem_lem_2 v]
    ring
  have hsum := MatrixLinearNs110.log_prime_eq_of_matrix_lem (d.summable F.MatrixLinearNs16 F.S F.matrix_linear_eq_lem_3304)
  calc _ = ∑ v, (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * F.MatrixLinearNs596 v -
          2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * (F.MatrixLinearNs596 v * F.delta b B v) -
          2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
            F.padicValLogPrimeDef_2 v ℓ * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * sumDef_190 F.MatrixLinearNs1918 b B * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) -
          ∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v -
          ∑ v, F.padicValMatrixPrimeDef ℓ v * ∑ i ∈ matrixDef_852 F.MatrixLinearNs1918 b, AnalyticZeroFree.nat_deg_exists_lem ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => matrix_linear_exists_lem_288 ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (coreArithmeticDef_2740 v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ F.MatrixLinearNs16 F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.padic_val_sum_le_of_prime_lem d ℓ hb h_step_hyp_29220 hB hfin]) (diff_on_diff_exists_lem_8 ℓ)
    _ ≤ A.tau_2 F.MatrixLinearNs16 F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (diff_on_diff_exists_lem_8 ℓ) ENNReal.toReal_nonneg

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
