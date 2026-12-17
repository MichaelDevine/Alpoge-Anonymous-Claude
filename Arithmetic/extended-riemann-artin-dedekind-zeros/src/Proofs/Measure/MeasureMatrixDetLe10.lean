module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureDistNnreal8
import Proofs.Measure.MeasureMatrixDetEqZero7
import Proofs.General.AuxEqLemmas43
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasurePolySubmoduleLe
import Proofs.Measure.MeasurePolyMatrixMono2
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Matrix.MatrixDetFinsetEq7
import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureMatrixDet33
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegrableEq50

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.MeasureMatrixNs38

variable {w : aux_sym_9833.AuxNs1686}

open Classical in
theorem dist_nnreal_le_of_log_lem {sc : AuxStruct286} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (h_step_33949 : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (h_step_38948 : 1 ≤ Hn) (h_step_11153 : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (h_step_39491 : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) (h_step_55626 : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (h_step_41229 : 0 ≤ D₁) (ho : 0 ≤ o) (h_step_6791 : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X)
    (hz : ∀ v, w.aux_sym_49 ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((aux_sym_5632 hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.AuxNs6603 (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P)) →
        ∀ s : aux_sym_7243 P, (∀ v, s ≠ ((ν v : ℤ) : aux_sym_7243 P)) → s * (pt.2 : aux_sym_7243 P) = (pt.1 : aux_sym_7243 P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = t • y v) →
          dist (w.A.auxDef_6224 P r) (((k : ℝ≥0) * t)⁻¹ • aux_sym_10283 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z' (s : OnePoint (aux_sym_7243 P))) ≤
            (∑ v, (dist (w.A.auxDef_6224 P ((z v).Y X)) (y v) + |(y v).aux_sym_181|)) / k + o + 10 / t := by
  classical
  generalize h_step_20107 : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have aux_sym_9449 : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have aux_sym_8683 : ∀ v, aux_sym_10207.AuxNs207.AuxNs243 (z v) R₁ D₁ o := fun v => aux_lem_8105 (z v) X hX (hz v)
  obtain ⟨aux_sym_9820, hzI, hfin, h_step_21322, hdist, -⟩ := dist_le_of_nnreal_lem_11 hk hν ht (R₀ := R) aux_sym_8683 hR X hX
  set aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => aux_sym_439 (ν v) with h_step_5611
  have aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1 := fun v => det_lem_46 (ν v)
  have hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0 := aux_lem_11125 hν
  set h_step_28628 : ℕ := ⌈Hn⌉₊ with h_step_6971
  have h_step_12313 : Hn ≤ (h_step_28628 : ℝ) := Nat.le_ceil Hn
  have h_step_43562 : (h_step_28628 : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h_step_53506 : 1 ≤ h_step_28628 := by exact_mod_cast (show (1 : ℝ) ≤ h_step_28628 by linarith)
  have hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ h_step_28628 := by
    intro v
    have h1 : (ν v).natAbs ≤ h_step_28628 := by
      have h2 : ((ν v).natAbs : ℝ) ≤ h_step_28628 := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (h_step_11153 v).trans h_step_12313
      exact_mod_cast h2
    unfold aux_sym_109
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [h_step_5611, aux_sym_439] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr aux_sym_2202.1
  have hoff : ∀ v, aux_sym_9587 v 0 0 * pt.1 + aux_sym_9587 v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply aux_sym_2202.2 v
    simp [h_step_5611, aux_sym_439] at h
    linarith
  have h_step_43670 : aux_sym_4249.ht pt ≤ Real.log h_step_28628 := by
    unfold aux_sym_4249.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ h_step_28628 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_step_55626.1.trans h_step_12313
    have a2 : (pt.2.natAbs : ℝ) ≤ h_step_28628 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_step_55626.2.trans h_step_12313
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ h_step_28628 := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast h_step_53506)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have h_step_41314 : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le aux_sym_799 (by linarith)
  have h_step_9608 : sc.T ≤ M := h_step_20107 ▸ le_mul_of_one_le_left aux_sym_4786.le h_step_41314
  have hM1 : 100 ≤ M := hT.trans h_step_9608
  have h_step_34021 : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 aux_sym_799) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have h_step_44630 : 2 * sc.T ≤ M := h_step_20107 ▸ mul_le_mul_of_nonneg_right h_step_34021 aux_sym_4786.le
  have aux_sym_3059 : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_4953 : 100 ≤ M ^ 3 := hM1.trans aux_sym_3059
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le aux_sym_4786 (h_step_9608.trans aux_sym_3059)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
  have h_step_38067 : Real.log h_step_28628 ≤ 1 + sc.T := by
    have h1 : Real.log h_step_28628 ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast h_step_53506) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_step_22923 : Real.log h_step_28628 ≤ M ^ 3 := by linarith
  have h_step_12408 : (0 : ℝ) ≤ R₁ + o := by linarith
  have h_step_31068 : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ aux_sym_9449.le; linarith
    linarith
  have h_step_53081 : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul h_step_33949 h_step_31068 (Nat.cast_nonneg _) aux_sym_4786.le
      _ = 6 * M := by rw [← h_step_20107]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    h_step_53081.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have h_step_49687 : ∑ v, w.d.D (aux_sym_9820 v) ≤ M := by
    calc ∑ v, w.d.D (aux_sym_9820 v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => h_step_21322 v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul h_step_33949 _ (by positivity) aux_sym_4786.le
          apply mul_le_mul_of_nonneg_left _ aux_sym_9449.le; linarith
      _ = M := by rw [← h_step_20107]; ring
  have hB : ∑ v, w.d.D (aux_sym_9820 v) ≤ M ^ 3 := h_step_49687.trans aux_sym_3059
  have h_step_46660 : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨h_step_30989, h_step_41516, h_step_10805, h_step_10328, h_step_50292⟩ :=
    dist_log_eq_zero_of_matrix_lem w.aux_sym_8186 sc.ω h_step_4953 hδ hδ₁ aux_sym_9587 aux_sym_6395 hap hH hp hoff h_step_53506 h_step_22923 hzI hfin hρ hB h_step_46660
  set aux_sym_849 := (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_9820 R hzI).aux_sym_347 (aux_sym_154 pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have h_step_36781 : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have aux_sym_7550 : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le aux_sym_6640 aux_sym_799)
  have h_step_47938 : ∀ v, |(aux_sym_9820 v).aux_sym_181| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := aux_sym_6440.dist_le_lem_339 hm (aux_sym_9820 v) (t • (z v).Y X)
    rw [aux_sym_6440.aux_sym_1080, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have h_step_32471 := IsRat.smul w.aux_sym_8186 (IsRat.aux_sym_2728 w.aux_sym_8186 h_step_30989 h_step_41516) c
  refine ⟨c • aux_sym_849.aux_sym_2728, h_step_32471.mono ?_ ?_, ?_, ?_⟩
  ·
    have aux_sym_1617 : |aux_sym_849.aux_sym_181| ≤ k * ((t : ℝ) * o + 4) := by
      rw [h_step_10805]
      calc |∑ v, (aux_sym_9820 v).aux_sym_181| ≤ ∑ v, |(aux_sym_9820 v).aux_sym_181| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => h_step_47938 v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h_step_36781]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left h_step_6791 aux_sym_9449.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |aux_sym_849.aux_sym_181|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ aux_sym_9449]
          linarith
  ·
    have h_step_8789 : (1 : ℝ) ≤ R := by
      have := mul_nonneg aux_sym_9449.le h_step_12408; linarith
    have h_step_42333 : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      h_step_20107 ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have h_step_4532 : (0 : ℝ) < h_step_28628 := by exact_mod_cast h_step_53506
    have h_step_53959 : (1 : ℝ) ≤ h_step_28628 := by exact_mod_cast h_step_53506
    have h_step_19180 : Real.log (2 * h_step_28628 * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos h_step_4532) aux_sym_6142).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos h_step_4532).ne' aux_sym_6142.ne', Real.log_mul (by norm_num) h_step_4532.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos aux_sym_6142
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have h_step_40671 : 0 ≤ aux_sym_4249.ht pt := Real.log_natCast_nonneg _
    have h_step_14704 : 0 ≤ Real.log (2 * h_step_28628 * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h_step_53959) aux_sym_6640) h_step_8789)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_53081 2
        _ = 36 * M ^ 2 := by ring
    have h_step_55720 : aux_sym_4249.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * aux_sym_4249.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * aux_sym_4249.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq h_step_55720 h_step_40671 (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_step_28628 * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_step_28628 * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * h_step_28628 * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq h_step_19180 h_step_14704 (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D aux_sym_849 ≤ 648037 * M ^ 3 := by linarith
    have h_step_8633 : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [h_step_36781]
    calc ((k : ℝ) * t)⁻¹ * w.d.D aux_sym_849 ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right h_step_8633 (by positivity)
      _ = M ^ 10 := by ring
  ·
    have h_step_35253 : (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_9820 R hzI).aux_sym_10349 (aux_sym_154 pt) := of_matrix_det_lem_11 aux_sym_6395 hap hp hoff aux_sym_9820 R hzI
    have h_step_14483 : (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_9820 R hzI).aux_sym_228.aux_sym_347 (aux_sym_154 pt) = aux_sym_849 := aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ h_step_35253
    have hd := aux_sym_10033.dist_sum_le_lem_20 (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_9820 R hzI) (nnrealDef_29 hν t R z X) rfl (aux_sym_154 pt) h_step_35253.1
    rw [h_step_14483] at hd
    have aux_sym_9320 : ∀ v, dist (aux_sym_9820 v) (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have aux_sym_6589 : dist (t • (z v).Y X) (aux_sym_9820 v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := dist_le_lem_78 (w := w) (x := t • (z v).Y X) (aux_lem_5951 (hzI v)) aux_sym_6589
      linarith
    have hsum : ∑ v, dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_9820 R hzI).z v) ((nnrealDef_29 hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => aux_sym_9320 v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := aux_sym_6440.dist_le_lem_184 hm aux_sym_849 ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 (aux_sym_154 pt))
    show dist (c • aux_sym_849.aux_sym_2728) (c • ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 (aux_sym_154 pt)).aux_sym_2728) ≤ o + 10 / t
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, h_step_36781]
    calc ((k : ℝ) * t)⁻¹ * dist aux_sym_849.aux_sym_2728 ((nnrealDef_29 hν t R z X).aux_sym_228.aux_sym_347 (aux_sym_154 pt)).aux_sym_2728
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
          linarith
  ·
    refine AuxNs26.AuxNs6603.mono sc.ω h_step_50292 le_rfl ?_
    intro P _ hP h_step_23297 s h_step_21342 h_step_37075 y z' hz'
    have h_step_26099 : Function.Injective fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) :=
      fun a b h => h_step_23297 (OnePoint.coe_injective h)
    have aux_sym_10077 : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) = 0 := by
      intro v
      show aux_sym_4479 (aux_sym_9587 v) (((ν v : ℤ) : aux_sym_7243 P), 1) = 0
      simp [aux_sym_4479, h_step_5611, aux_sym_439]
    have hsr : (s : OnePoint (aux_sym_7243 P)) ∉ Set.range fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
      rintro ⟨v, aux_sym_6589⟩
      exact h_step_21342 v (OnePoint.coe_injective aux_sym_6589).symm
    have aux_sym_8119 : (aux_sym_10033.aux_sym_283 (s : OnePoint (aux_sym_7243 P))).1 * (pt.2 : aux_sym_7243 P) =
        (aux_sym_10033.aux_sym_283 (s : OnePoint (aux_sym_7243 P))).2 * (pt.1 : aux_sym_7243 P) := by
      show s * (pt.2 : aux_sym_7243 P) = 1 * (pt.1 : aux_sym_7243 P)
      rw [one_mul]; exact h_step_37075
    have h := hP _ h_step_26099 aux_sym_10077 _ hsr aux_sym_8119 z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.auxDef_6224 P (aux_sym_9820 v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.auxDef_6224 P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.auxDef_6224 P (aux_sym_9820 v)) (t • y v)
          ≤ dist (w.A.auxDef_6224 P (aux_sym_9820 v)) (w.A.auxDef_6224 P (t • (z v).Y X)) +
            dist (w.A.auxDef_6224 P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.auxDef_6224 P ((z v).Y X)) (y v) := by
            gcongr
            · exact (aux_lem_20003 P _ _).trans (hdist v)
            · rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
    have e2 : |∑ v, (t • y v).aux_sym_181| ≤ t * ∑ v, |(y v).aux_sym_181| := by
      simp only [aux_sym_6440.aux_sym_1080]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have aux_sym_7858 : ∑ v, dist (w.A.auxDef_6224 P (aux_sym_9820 v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.auxDef_6224 P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.auxDef_6224 P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set aux_sym_2788 := ∑ v, dist (w.A.auxDef_6224 P ((z v).Y X)) (y v)
    set aux_sym_10453 := ∑ v, |(y v).aux_sym_181|
    have h_step_35489 : (1 : ℝ) ≤ sc.T := by linarith
    have h_step_2030 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * aux_sym_2788 + 1 / sc.T + t * aux_sym_10453) ≤
        (aux_sym_2788 + aux_sym_10453) / k + o + 10 / t := by
      have aux_sym_755 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * aux_sym_2788 + 1 / sc.T + t * aux_sym_10453) =
          o + 4 / t + (aux_sym_2788 + aux_sym_10453) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have aux_sym_6595 : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le aux_sym_6640 h_step_35489) aux_sym_9449.le
          _ = k * t * sc.T := by ring
      have aux_sym_8197 : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le aux_sym_9449 aux_sym_6595
      have h_step_33036 : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
      rw [aux_sym_755]; linarith
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_36781]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h_step_2030
    linarith [h, e2, aux_sym_7858]

end aux_sym_10207.aux_sym_5838.AuxNs4733
