module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.ConvexMeasure.CoreArithmeticNs1810AbsLePred70
public import Proofs.CoreArithmetic.CoreArithmeticNs1810SumEq2474
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810CombinatoricsGraph458
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure462Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

theorem log_sum_le_lem_8 {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, coreArithmeticDef_2634 (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have h_log_le_hyp_116 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_abs_hyp_36 : ∀ s ∈ Finset.range ν, coreArithmeticDef_2634 (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold coreArithmeticDef_2634
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, coreArithmeticDef_2634 (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum h_abs_hyp_36
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have h_eq_hyp_9550 : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have h_log_le_hyp_998 : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem log_le_lem_576 {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : coreArithmeticDef_2634 (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have h_eq_hyp_1320 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold coreArithmeticDef_2634
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem log_inj_abs_le_lem_2 : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.convex_measure_eq_lem_120 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨ArtinGaloisNs674, val_fld_1540, hD⟩ := log_inj_abs_le_lem_6
  obtain ⟨PolynomialRingsNs1868, val_fld_4990, hB⟩ := log_inj_abs_le_lem_8
  obtain ⟨MatrixLinearNs1582, hF⟩ := log_inj_le_lem
  refine ⟨61 * ArtinGaloisNs674 + 25 * PolynomialRingsNs1868 + |MatrixLinearNs1582|, fun A d k E node H R ν hk hinj hH hn h_ne_zero_hyp_186 h_supp_mem_hyp_58 h_le_hyp_14184 => ?_⟩
  subst h_le_hyp_14184
  have hz : ∀ v, ConvexMeasureNs836 (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [h_supp_mem_hyp_58 v] at h
  have hfin : ∀ v, A.ConvexMeasureReductionNs2 (E.z v) := E.fin
  have h_lt_hyp_1960 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_630 : ∀ t, ArtinGaloisNs2456 node d (2 ^ t) (coreArithmeticDef_778 E.z (2 ^ t)) ≤ ArtinGaloisNs2456 node d 1 (coreArithmeticDef_778 E.z 1) +
      ∑ s ∈ Finset.range t, (ArtinGaloisNs674 * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (1 - (i : ℝ)))) +
        ArtinGaloisNs674 * coreArithmeticDef_2634 (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := sum_le_lem_1534 (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (ArtinGaloisNs674 * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (1 - (i : ℝ)))) +
        ArtinGaloisNs674 * coreArithmeticDef_2634 (12 * k * 2 ^ s)) =
      ArtinGaloisNs674 * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (i : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((E.z v).step (1 - (i : ℝ)))) +
        ArtinGaloisNs674 * ∑ s ∈ Finset.range ν, coreArithmeticDef_2634 (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have h_step_hyp_40776 : (0 : ℝ) ≤ ArtinGaloisNs674 * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy h_step_hyp_40776
  have hM := mul_le_mul_of_nonneg_left (log_sum_le_lem_8 (ν := ν) hk) val_fld_1540
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have h_eq_hyp_2808 := mul_le_mul_of_nonneg_left (log_le_lem_576 hk (Nat.one_le_two_pow (n := ν))) val_fld_4990
  have h_eq_hyp_4292 := hF A d k E node (2 ^ ν) hk hinj h_ne_zero_hyp_186 h_supp_mem_hyp_58 Nat.one_le_two_pow
  have IsPolyCoeffNatDegLePred6 := sum_eq_lem_144 d E h_supp_mem_hyp_58
  have h_eq_hyp_5814 : ArtinGaloisNs2456 node d (2 ^ ν) (coreArithmeticDef_778 E.z (2 ^ ν)) =
      d.deg (coreArithmeticDef_778 E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (coreArithmeticDef_778 E.z (2 ^ ν))) := rfl
  have hst := core_arithmetic_exists_lem_630 ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have val_fld_1626 : MatrixLinearNs1582 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |MatrixLinearNs1582| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show MatrixLinearNs1582 * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      MatrixLinearNs1582 * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self MatrixLinearNs1582) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by positivity
  push_cast at h_eq_hyp_4292 hA hM hbase h_eq_hyp_2808 hst val_fld_1626 hE ⊢
  nlinarith [h_eq_hyp_4292, hA, hM, hbase, h_eq_hyp_2808, hst, val_fld_1626, hE, hT, IsPolyCoeffNatDegLePred6, h_eq_hyp_5814, abs_nonneg MatrixLinearNs1582]

theorem log_inj_abs_le_lem_4 : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (E : WittSubspaceNs624 A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.convex_measure_eq_lem_120 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := log_inj_abs_le_lem_2
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn h_ne_zero_hyp_186 h_supp_mem_hyp_58 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have h_le_hyp_668 : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, ConvexMeasureNs836 (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [h_supp_mem_hyp_58 v] at h
    exact h.mono hR1
  let E' : WittSubspaceNs624 A k := ⟨ConvexMeasureNs2026.MatrixLinearNs2790.matrixLinearDef_1106 E.toData2 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.submoduleZmodDef_2, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn h_ne_zero_hyp_186 (fun _ => rfl) rfl
  have hoff : E.MatrixLinearNs2764 (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, h_ne_zero_hyp_186 v, convexMeasureDef_306, matrixMatrixDef_262]
  have h_step_hyp_26934 : E.convex_measure_eq_lem_120 (1, 0) = E'.convex_measure_eq_lem_120 (1, 0) := by
    rw [← E.toData2.convex_measure_ne_zero_lem_170 hoff, ← ConvexMeasureNs2026.MatrixLinearNs2790.matrix_linear_eq_lem_8952 E.toData2 (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.toData2.convex_measure_ne_zero_lem_170 hoff
  have h' : d.D (E.convex_measure_eq_lem_120 (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [h_step_hyp_26934]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_hyp_38272 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast h_le_hyp_668
  have h_lt_hyp_1960 : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h_le_hyp_4022 : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have diff_on_diff_exists_lem_8 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have h_log_le_hyp_966 : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have h_mem_hyp_2608 : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) diff_on_diff_exists_lem_8 h_log_le_hyp_966 (by positivity)
    have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_right (le_abs_self C) h_mem_hyp_2608
    have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
  linarith [h', a1, a2]

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
