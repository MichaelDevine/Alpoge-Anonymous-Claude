import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4
import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420Part2
import Proofs.CoreArithmetic.CoreArithmeticNs4020TowerPart3
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part3
import Proofs.CoreArithmetic.ECoreArithmeticLePart4
import Proofs.CoreArithmetic.CoreArithmeticNs4020BoundsMatrixLinear1048Part3
import Proofs.CoreArithmetic.CoreArithmeticNs4020AbsEq1510Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs4020CombinatoricsGraphLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticEqPart18
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticEqPart17
import Proofs.CombinatoricsGraph.CoreArithmeticNs4020CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticLePart5
import Proofs.CoreArithmetic.CoreArithmeticNs4020CombinatoricsGraphEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticEqPart16
import Proofs.MatrixLinear.CoreArithmeticNs4020MatrixLinearLePart3
import Proofs.MatrixLinear.CoreArithmeticNs4020ConvexMeasureMemPart3
import Proofs.CoreArithmetic.CoreArithmeticNs4020WordAbsSumExistsPart3
import Proofs.CoreArithmetic.CoreArithmeticNs4020MatrixLinearEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs4020OrderCoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs3914FieldCoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3914TowerCoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.CoreArithmeticNs3914ConeConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs3914CoreArithmeticEqPart8
import Proofs.CombinatoricsGraph.CoreArithmeticNs3914CombinatoricsGraphLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs3914PolynomialRingsMvpolyPart2

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108 convex_measure_le_lem_1798 convex_measure_le_lem_308)
open Arithmetic2.E.CoreArithmeticNs4020 (IsCoreArithmeticExistsPred474)

namespace CoreArithmeticNs1642

theorem log_le_lem_12 {J t : ℝ} {n k : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg matrix_eq_zero_lem_168]) hk)
      (by norm_num)).trans h

theorem core_arithmetic_le_lem_18 {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem combinatorics_graph_le_lem_848 {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * coreArithmeticDef_1102 t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * coreArithmeticDef_1102 t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold coreArithmeticDef_1102; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem polynomial_rings_le_lem {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [core_arithmetic_le_lem_18 ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end CoreArithmeticNs1642

open CoreArithmeticNs1642 in
theorem core_arithmetic_prop_of_prime_lem_104 (sizes : IsLogLePred20) {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (h : d.IsLogLePred30 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ConvexMeasureNs280 (p := p) (A.res p) n η Λ → Prop}
    (IsAbsExistsPred204 : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : ConvexMeasureNs280 (p := p) (A.res p) n η Λ, (𝒥.IsCardZmodLePred ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          ConvexMeasureIncNs (p := p) (A.res p) n l η,
        CoreArithmeticNs4020.IsCoreArithmeticExistsPred474 S ∧ ∀ (j : Fin n) E, MatrixLinearNs1134 E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.convexMeasureDef_4 (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t) (matrix_eq_zero_lem_168 : t ^ (coreArithmeticDef_50 n * 530) ≤ J)
    (h_lin_indep_not_hyp : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        ConvexMeasureBoxNs.ArtinGaloisNs1272 d Q n 10 2 (coreArithmeticDef_50 n) (coreArithmeticDef_50 n * 530) J t := by
  have hb : 1 ≤ coreArithmeticDef_50 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ coreArithmeticDef_50 n - 1 ∧
      coreArithmeticDef_1512 2000 n + 4 ≤ coreArithmeticDef_50 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ coreArithmeticDef_50 n * 530 := by
    unfold coreArithmeticDef_50; omega
  have m₁ : n ≤ coreArithmeticDef_1512 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ coreArithmeticDef_1512 2000 n := le_max_right _ _
  have m₃ : 10 ≤ coreArithmeticDef_1512 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : ConvexMeasureSitesNs := ⟨coreArithmeticDef_1512 2000 n, coreArithmeticDef_50 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : ConvexMeasureBoxNs.AbelianHeightsNs314 (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := convex_measure_le_lem_1798.1 ((Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by omega)).and
      (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518.and
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 1 (convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)))))
  have computable_eq_lem_80 : (7 : ℝ) ≤ t := (convex_measure_le_lem_308 (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have h_le_hyp_12008 : (7 : ℝ) ≤ J :=
    computable_eq_lem_80.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans matrix_eq_zero_lem_168)
  have diff_on_diff_exists_lem_8 : Real.log J ≤ t := by
    have := log_le_lem_12 (k := 1) (by linarith) hn h_lin_indep_not_hyp
    linarith [core_arithmetic_le_lem_18 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ coreArithmeticDef_50 n / 2 ≤ l → l ≤ t ^ coreArithmeticDef_50 n → ConvexMeasureSitesNs.ConvexMeasureSitesNs2 ⟨J, l⟩ :=
      fun l hl hl' => by
    have deriv_coeff_nat_deg_le_lem_6 : t ^ (coreArithmeticDef_50 n - 1) ≤ l :=
      calc t ^ (coreArithmeticDef_50 n - 1) = t ^ (coreArithmeticDef_50 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (coreArithmeticDef_50 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ coreArithmeticDef_50 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, deriv_coeff_nat_deg_le_lem_6, ?_, diff_on_diff_exists_lem_8⟩
    calc l ^ 530 ≤ (t ^ coreArithmeticDef_50 n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) deriv_coeff_nat_deg_le_lem_6) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, coeff_abs_eq_zero_lem s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have val_fld_128 : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    IsAbsExistsPred204 p _ Λ hη val_fld_128 (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (h_le_hyp_12008.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_finrank_log_le_lem_8 => ?_⟩
  have h_step_hyp_7150 := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.CoreArithmeticNs2686 ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (coreArithmeticDef_50 n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := log_le_lem_12 (k := (j : ℕ) + 1) (by linarith) hj h_lin_indep_not_hyp
  have adm : CoreArithmeticNs4020.MatrixLinearNs106 n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, h_step_hyp_7150⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) h_lin_indep_not_hyp ((j : ℕ) + 1) hj z hz₀ hz' L log_height_finrank_log_le_lem_8
  have h_sum_hyp_8 := combinatorics_graph_le_lem_848 (show 1 ≤ t by linarith) hdj
  obtain ⟨schemes_curves_prop_lem_1272, h_step_hyp_23802, h_step_hyp_58940⟩ := hl.mono (h_step_hyp_27018 := coreArithmeticDef_1504 ⟨J, l⟩ 5) (e' := coreArithmeticDef_1504 ⟨J, l⟩ 5) h_sum_hyp_8 h_sum_hyp_8
  refine ⟨y, schemes_curves_prop_lem_1272, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_step_hyp_23802, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := polynomial_rings_le_lem (b := coreArithmeticDef_50 n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108, Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_step_hyp_4554 : DependsOn (fun ω => E ω ≠ matrixLinearDef_666 _ L ω) (I : Set CombinatoricsGraphNs16) := fun ω ω' hω => by
      simp only [matrixLinearDef_666, convex_measure_iff_lem_274.2 hI hω, convex_measure_iff_lem_274.2 hI' hω]
    have := h_step_hyp_58940 ⟨p, h₁, h₂⟩ hp E ⟨hE, (abs_eq_lem_698 h_step_hyp_4554).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, e_t]; linarith)

end Arithmetic2.E.CoreArithmeticNs3914

end

end

namespace Arithmetic2.E.CoreArithmeticNs3914

open Arithmetic2.E.CoreArithmeticNs4020

theorem core_arithmetic_eq_lem_3690 : IsLogLePred20 := by
  have h_step_hyp_45632 : IsPrimeMemPred20 := core_arithmetic_eq_lem_23846
  have h_step_hyp_1422 : CoreArithmeticStruct290 := core_arithmetic_eq_lem_5528
  have h_step_hyp_23672 : IsCoreArithmeticLePred426 := core_arithmetic_eq_lem_4926
  have h_step_hyp_21286 : IsLogLePred70 := core_arithmetic_le_lem_2204
  have h_step_hyp_8612 : IsPrimeEqPred72 := core_arithmetic_eq_lem_9898 core_arithmetic_eq_lem_6786
  have h_step_hyp_50684 : CombinatoricsGraphNs634 := combinatorics_graph_subset_lem_6
      (core_arithmetic_eq_lem_1512 h_step_hyp_45632 inj_zmod_eq_lem_16 core_arithmetic_eq_lem_5600) core_arithmetic_le_lem_2694
  have h_step_hyp_55878 : MatrixLinearNs916 := matrix_linear_prop_lem_690 matrix_linear_eq_lem_12814 h_step_hyp_23672 h_step_hyp_21286 h_step_hyp_50684
  have h_step_hyp_5104 : IsCoreArithmeticExistsPred250 := core_arithmetic_prop_lem_1982 h_step_hyp_23672 h_step_hyp_21286 core_arithmetic_eq_lem_5684 h_step_hyp_55878
  have h_step_hyp_38186 : CoreArithmeticNs3830 := core_arithmetic_prop_lem_2690 h_step_hyp_23672 h_step_hyp_21286 h_step_hyp_1422 (core_arithmetic_eq_lem_2102 h_step_hyp_1422)
  have h_step_hyp_56286 : IsCoreArithmeticLePred92 := core_arithmetic_prop_lem_2534 h_step_hyp_23672 h_step_hyp_21286 h_step_hyp_5104
      (core_arithmetic_lt_lem_414 h_step_hyp_45632) core_arithmetic_eq_lem_7166 h_step_hyp_38186
    core_arithmetic_eq_lem_22496 core_arithmetic_eq_lem_13640 core_arithmetic_eq_lem_578
  have h_step_hyp_3902 : CoreArithmeticNs2458 :=
    core_arithmetic_prop_lem_1810 core_arithmetic_eq_lem_8160 h_step_hyp_8612 (core_arithmetic_eq_lem_17272 core_arithmetic_eq_lem_6786 h_step_hyp_8612) core_arithmetic_eq_lem_13902
  have h_step_hyp_29156 : IsCoreArithmeticLePred458 := core_arithmetic_prop_lem_1134 h_step_hyp_23672 h_step_hyp_21286
      (core_arithmetic_prop_lem_1054 h_step_hyp_23672 h_step_hyp_21286 h_step_hyp_1422 core_arithmetic_eq_lem_9854) h_step_hyp_38186
    core_arithmetic_eq_lem_7574 core_arithmetic_eq_lem_17712 combinatorics_graph_eq_lem_5150 h_step_hyp_3902 core_arithmetic_eq_lem_17344
        (core_arithmetic_le_lem_4388 h_step_hyp_1422) core_arithmetic_eq_lem_7166 core_arithmetic_eq_lem_13640 core_arithmetic_eq_lem_9106
  have h_step_hyp_12804 : IsAbsExistsPred244 := core_arithmetic_prop_lem_1586 h_step_hyp_23672 h_step_hyp_21286 supp_sum_mem_lem_38
  exact @core_arithmetic_prop_lem_2946 h_step_hyp_23672 h_step_hyp_56286 h_step_hyp_29156 h_step_hyp_12804 core_arithmetic_eq_lem_20186 combinatorics_graph_lt_lem_92 combinatorics_graph_eq_lem_996 polynomial_rings_exists_of_prime_lem core_arithmetic_le_lem_1226
      core_arithmetic_lt_lem_562 core_arithmetic_eq_lem_24510
    core_arithmetic_eq_lem_19848 core_arithmetic_eq_lem_7320 combinatorics_graph_eq_lem_894 core_arithmetic_eq_lem_24268 combinatorics_graph_eq_lem_2776 combinatorics_graph_eq_lem_3626 core_arithmetic_eq_lem_23854
        core_arithmetic_eq_lem_948 core_arithmetic_eq_lem_9506
    core_arithmetic_eq_lem_23550

end Arithmetic2.E.CoreArithmeticNs3914
