module
public import Proofs.MatrixLinear.MatrixLinearNs2048CoeffSumEq
public import Proofs.ArtinGalois.MatrixLinearNs2048CombinatoricsGraphEq
public import Proofs.MatrixLinear.MatrixLinearNs2048CoeffProdNe
public import Proofs.ArtinGalois.MatrixLinearNs2048InjMatrix10
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEq
public import Proofs.ArtinGalois.MatrixLinearNs2048LogSumLe
public import Proofs.ArtinGalois.MatrixLinearNs2048ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs2048SumMem114
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEqPart2
public import Proofs.ArtinGalois.MatrixLinearNs2048SumEq1794
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def IsLogSumLePred10 (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.ArtinGaloisNs1830 k) (R : ℕ), E.H ≤ H → E.MatrixLinearNs2764 (0, 1) → 1 ≤ R → (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R) →
    h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) ≤ ∑ v, h.height_2 (E.z v) + C * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 + C * R * Real.log (2 * R)

def IsLogSumExistsPred8 (k H CoreArithmeticNs1650 : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.ArtinGaloisNs1830 k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ CoreArithmeticNs1650 →
    E.MatrixLinearNs2764 (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R) →
      h.height_2 (E.convex_measure_eq_lem_120 (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.height_2 (E.z v) + C * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem matrix_linear_eq_lem_120 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ IsLogSumLePred10 h k H C := by
  obtain ⟨CoreArithmeticNs3552, h_le_hyp_604, htop⟩ := log_le_lem_1490 h k H
  obtain ⟨LinearRecurrenceNs138, hCs, hsum⟩ := log_sum_le_lem_70 h k H
  obtain ⟨Cb, h_step_hyp_9860, hbase⟩ := artin_galois_le_lem_2910 h k H
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * LinearRecurrenceNs138 + 4 * CoreArithmeticNs3552 + 6 * LinearRecurrenceNs138 + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.ConvexMeasureReductionNs2 (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have h_eq_hyp_2588 : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have h_le_hyp_972 : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at h_eq_hyp_2588
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have h_mem_hyp_2100 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (2 ^ ν) := fun v => (hz v).mono h_eq_hyp_2588
  have hzI : ∀ v, ∃ R' : ℕ, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (a : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => matrixDef_2 h E (artinGaloisDef_522 h E.z (2 ^ i)) (2 ^ i) with hf
  have core_arithmetic_exists_lem_630 : ∀ i, f i - LinearRecurrenceNs138 * (2 : ℝ) ^ i * ∑ v, T i v - LinearRecurrenceNs138 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (LinearRecurrenceNs138 * (2 : ℝ) ^ i * ∑ v, T i v + LinearRecurrenceNs138 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [core_arithmetic_exists_lem_630 n]
  have h_step_hyp_5336 : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have h_step_hyp_26082 : primeDef_2 h (artinGaloisDef_522 h E.z (2 ^ ν)) (2 ^ ν) = primeDef_2 h E.z (2 ^ ν) := by
    unfold primeDef_2 artinGaloisDef_522
    congr 1
    funext p
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.sumDef_304 (polynomialRingsDef_682 h E E.z (2 ^ ν)) - h.sumDef_304 (primeDef_2 h E.z (2 ^ ν)) := by
    simp only [hf, matrixDef_2, polynomialRingsDef_682, artinGaloisDef_1432]
    rw [h_step_hyp_26082]
  have h_mem_hyp_2526 := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow h_mem_hyp_2100
  have hvb := sum_eq_lem_1794 h E.z hfin (2 ^ ν) h_mem_hyp_2100
  set N : ℝ := ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 with hN
  have val_fld_4070 : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * norm_integral_eq_of_measurable_lem (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => sum_le_lem_1534 h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have h_step_hyp_38272 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h_le_hyp_13258 : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast h_le_hyp_972
  have h_le_hyp_4870 : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have h_log_le_hyp_810 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have h_step_hyp_61424 : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have h_eq_hyp_9550 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have h_log_le_hyp_508 : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have h_log_hyp_414 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right h_eq_hyp_9550 h_ne_zero_hyp_608
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul h_le_hyp_13258 h_log_le_hyp_508 h_ne_zero_hyp_608 (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have h_step_hyp_21848 : CoreArithmeticNs3552 * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * CoreArithmeticNs3552 * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc CoreArithmeticNs3552 * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = CoreArithmeticNs3552 * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ CoreArithmeticNs3552 * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_le_hyp_13258 hl h_ne_zero_hyp_608 (by linarith)) h_le_hyp_604
      _ = 4 * CoreArithmeticNs3552 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have artin_galois_exists_lem_376 : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170]
    exact mul_le_mul_of_nonneg_left h1 h_step_hyp_9860
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (LinearRecurrenceNs138 * (2 : ℝ) ^ i * ∑ v, T i v + LinearRecurrenceNs138 * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      LinearRecurrenceNs138 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        LinearRecurrenceNs138 * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left h_log_hyp_414 hCs
  have matrix_linear_le_lem_2088 : 0 ≤ (4 * CoreArithmeticNs3552 + 6 * LinearRecurrenceNs138 + Cb / Real.log 2) * N := by positivity
  have matrix_linear_lt_lem_352 : 0 ≤ 4 * LinearRecurrenceNs138 * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [h_mem_hyp_2526, h_step_hyp_21848, artin_galois_exists_lem_376, h_step_hyp_5336, hc, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352]

theorem core_arithmetic_exists_lem_282 (k H CoreArithmeticNs1650 : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ IsLogSumExistsPred8 h k H CoreArithmeticNs1650 C := by
  obtain ⟨C, hC, h_cont_hyp_126⟩ := matrix_linear_eq_lem_120 h k (2 * H * (1 + CoreArithmeticNs1650))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_step_hyp_14522
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have h_step_hyp_38878 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have h_ne_zero_hyp_174 : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ CoreArithmeticNs1650 := hs
  have val_fld_2826 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_step_hyp_1538 : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + CoreArithmeticNs1650) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) = ((E.submoduleZmodDef_2 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.submoduleZmodDef_2 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := h_step_hyp_38878 0 j
    have g2 := h_step_hyp_38878 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have polynomial_rings_not_lem_24 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.submoduleZmodDef_2 v i 0 : 𝓞 L) : L)
    have log_sum_prod_exists_lem := NumberField.house_nonneg ((E.submoduleZmodDef_2 v i 1 : 𝓞 L) : L)
    push_cast
    have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 polynomial_rings_not_lem_24 (by linarith),
      mul_le_mul h_ne_zero_hyp_174 (by linarith : 1 + hs' ≤ 1 + (CoreArithmeticNs1650 : ℝ)) (by linarith) h_ne_zero_hyp_280]
  have h_le_hyp_1782 : 1 ≤ 2 * H * (1 + CoreArithmeticNs1650) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have h_step_hyp_20590 : E.MatrixLinearNs2764 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := h_cont_hyp_126 (ArtinGaloisNs2854.move h E γ hγ _ h_le_hyp_1782 h_step_hyp_1538) R (ArtinGaloisNs2854.convex_measure_eq_lem_2322 E γ hγ _ h_le_hyp_1782 h_step_hyp_1538).le
    (ArtinGaloisNs2854.combinatorics_graph_eq_lem_1886 E γ hγ _ h_le_hyp_1782 h_step_hyp_1538 h_step_hyp_20590) hR hz
  rw [ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem_12 E γ hγ _ h_le_hyp_1782 h_step_hyp_1538 h_step_hyp_20590, hcol, ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem_10] at key
  exact key

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
