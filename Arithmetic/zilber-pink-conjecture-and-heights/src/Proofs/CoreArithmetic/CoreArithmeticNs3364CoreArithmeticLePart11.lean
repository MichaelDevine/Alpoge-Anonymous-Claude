import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmetic2672Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a b a']

private theorem core_arithmetic_le_lem_3588 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CoreArithmeticNs104 d n} (hK : K.CoreArithmeticNs1444) {c c' : ℕ}
    (hcc : c + c' ≤ K.Q ^ 9) : 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_step_hyp_39990 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.core_arithmetic_le_lem_4090
  have hμ := hK.core_arithmetic_le_lem_5734
  have hq := hK.core_arithmetic_le_lem_4584 60
  have h_eq_hyp_32 := hK.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 20) (by norm_num)
  have h_eq_hyp_8068 := (hK.core_arithmetic_le_lem_4584 9).le
  have e1 : K.S.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right hK.tr.2 hμ
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 (hK.coreArithmeticDef_1400.2.2.trans e1)
  have matrix_linear_eq_lem_9940 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    calc 2 * (((c : ℝ) + c') * K.D₀) = (2 * ((c : ℝ) + c')) * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 20 * K.D₀ := mul_le_mul_of_nonneg_right (by linarith) hD.le
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hq.le).trans e2

theorem core_arithmetic_eq_lem_23112 : IsCoreArithmeticEqPred1880 := by
  intro core_arithmetic_prop_lem_3032 A d n ι _ _ K dep τ a hK _ T T' U U' ϱ h_step_hyp_29182 c c' hT
  obtain ⟨-, -, -, -, -, -, -, mono, both, -, -, -, h_step_hyp_5154, -⟩ := core_arithmetic_prop_lem_3032.coprimeDef_2
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := core_arithmetic_prop_lem_3032.steps
  obtain ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2, matrix_linear_ne_zero_lem_350⟩ := hT
  have hD := hK.core_arithmetic_le_lem_4090
  have hμ := hK.core_arithmetic_le_lem_5734
  refine ⟨fun h_lt_hyp_82 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    refine ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      mono K.S _ _ _ _ matrix_linear_ne_zero_lem_350 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans h_lt_hyp_82⟩⟩
  obtain ⟨h_step_hyp_23780, h_step_hyp_53506, h_step_hyp_6138⟩ := hT'
  obtain ⟨-, hi, hsup, hinf⟩ := hI A d T T' h_mem_hyp_3980 h_step_hyp_23780
  have hsum : ∀ s : Finset Nat.Primes, ∑ P ∈ s, A.matrixPrimeDef_8 P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le := (PlacedTensorLiouville.CoreArithmeticNs3746.log_prime_eq_lem_2 d h_mem_hyp_3980 h_step_hyp_23780).sum_le_tsum s
      fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold CoreArithmeticNs908.logPrimeAbsDef at hi
    calc ∑ P ∈ s, A.matrixPrimeDef_8 P T T' * Real.log (P : ℕ) = ∑ P ∈ s, Real.log (P : ℕ) * A.matrixPrimeDef_8 P T T' :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ 4 - d.deg T - d.deg T' := le.trans hi
      _ ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have idealDef_180 := h_step_hyp_5154 K.S (fun P => A.matrixPrimeDef_8 P T T') (((c : ℝ) + c') * K.D₀) (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := hK.core_arithmetic_le_lem_4584 60; positivity) hsum
  have h_eq_hyp_14 := both K.S _ _ _ _ (both K.S _ _ _ _ matrix_linear_ne_zero_lem_350 h_step_hyp_6138) idealDef_180
  have h_card_hyp_132 := core_arithmetic_le_lem_3588 hK hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith
  refine ⟨⟨MatrixLinearNs110.convex_measure_eq_lem_6516 h_mem_hyp_3980 h_step_hyp_23780, ?_, mono K.S _ _ _ _ h_eq_hyp_14 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨MatrixLinearNs110.convex_measure_eq_lem_690 h_mem_hyp_3980 h_step_hyp_23780, ?_, mono K.S _ _ _ _ h_eq_hyp_14 count fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · have r := (hR A d P T T' h_mem_hyp_3980 h_step_hyp_23780).1
    have s := core_arithmetic_le_lem_4666 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · have r := (hR A d P T T' h_mem_hyp_3980 h_step_hyp_23780).2
    have s := core_arithmetic_le_lem_4044 (A.red P T) (A.red P T') (U P E) (U' P E)
    linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

end Arithmetic2.E.CoreArithmeticNs3364
