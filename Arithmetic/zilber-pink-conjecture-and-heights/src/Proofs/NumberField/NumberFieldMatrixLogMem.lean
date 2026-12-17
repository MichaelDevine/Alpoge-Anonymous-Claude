import Proofs.NumberField.NumberFieldEnnrealNnreal7
import Proofs.NumberField.NumberFieldNnreal4
import Proofs.Matrix.MatrixDistNnrealLe2
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureFilterDistEqZero4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs2271

theorem finset_sum_mem_lem_15 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : A.F × A.F} (hp : E.aux_sym_10349 p) :
    aux_sym_2804 (E.aux_sym_347 p).aux_sym_2728 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_3844.aux_sym_6360 (E.aux_decl_973 (e + 1)) -
        (2 * E.aux_sym_5734 + 1) * ∑ v, (E.z v).aux_sym_181 - E.aux_sym_5734 * (E.aux_sym_5734 + 1) * A.M.aux_sym_127 - (∑ v, (E.z v).aux_sym_181) ^ 2 := by
  have a := aux_sym_10033.AuxStruct29.finset_sum_mem_lem_51 E.toAuxStruct29 hp.1
  have b := aux_sym_10033.AuxStruct29.sum_eq_lem_765 E.toAuxStruct29 hp.1
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hp] at a b
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  rw [aux_sym_6440.aux_eq_lem_10909 hm, b]
  linarith

theorem aux_eq_lem_10444 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p p' : A.F × A.F} (hp : E.aux_sym_10349 p) (hp' : E.aux_sym_10349 p') :
    aux_sym_2804 (E.aux_sym_347 p).aux_sym_2728 = aux_sym_2804 (E.aux_sym_347 p').aux_sym_2728 := by
  rw [← Real.sqrt_sq (aux_sym_6881 (E.aux_sym_347 p).aux_sym_2728), ← Real.sqrt_sq (aux_sym_6881 (E.aux_sym_347 p').aux_sym_2728),
    finset_sum_mem_lem_15 A E hp, finset_sum_mem_lem_15 A E hp']

end AuxNs2271

open AuxNs2271 in
theorem aux_lem_19894 (h_step_5812 : AuxNs2064.AuxNs5136) (h_step_23767 : AuxNs2064.AuxNs5213) : distNnrealSumDef := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_10213 : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  have hs0 : ∀ v, (0 : A.AuxStruct4) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_step_19014 : C.E.aux_sym_10349 (0, 1) := by simpa using AuxNs3802.AuxNs1164.aux_sym_90 C hs0
  have aux_sym_2477 : A.AuxNs1526 (C.E.aux_sym_347 (0, 1)) := by simpa [AuxStruct6.AuxStruct209.aux_sym_347] using AuxNs3802.AuxNs1164.fin C hs0
  have aux_sym_3998 : aux_sym_10033.AuxNs2652 (C.E.aux_sym_347 (0, 1)) (k * R) := by simpa [AuxStruct6.AuxStruct209.aux_sym_347] using AuxNs3802.AuxNs1164.aux_lem_5670 C hs0
  refine ⟨AuxNs2064.finsetSumDef_89 A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_step_5812 A C.E h_step_19014 s).trans ?_
    have hD := A.aux_sym_3481 aux_sym_2477
    have aux_sym_5417 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [aux_sym_10964, C.aux_sym_5829, h_step_10213, C.aux_sym_7207]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) aux_sym_5417]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have aux_sym_7870 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have aux_sym_10045 : ∀ v, (((q : ℕ) ^ m : ℕ) : A.AuxStruct4) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_step_9979 : C.E.aux_sym_10349 ((u : A.F), 1) := by simpa [hu] using AuxNs3802.AuxNs1164.aux_sym_90 C aux_sym_10045
  have e0 : C.aux_sym_347 0 = C.E.aux_sym_347 (0, 1) := by simp [AuxStruct6.AuxStruct209.aux_sym_347]
  have e1 : C.aux_sym_347 ((q : ℕ) ^ m) = C.E.aux_sym_347 ((u : A.F), 1) := by simp [AuxStruct6.AuxStruct209.aux_sym_347, hu]
  obtain ⟨z', aux_sym_403, aux_sym_7502, -, aux_sym_9322⟩ := A.dist_le_of_nnreal_lem_53 aux_sym_2477 (aux_sym_10033.AuxNs2652.aux_sym_7862 aux_sym_3998) ((k : ℝ≥0)⁻¹)
  have h_step_34924 : aux_sym_10033.AuxNs2652 z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at aux_sym_7502
  have G := h_step_23767 A C.E q h_step_19014 aux_sym_7870.ne' h_step_9979 aux_sym_403 h_step_34924
  rw [hvu] at G
  push_cast at G
  have aux_sym_1771 := aux_sym_10033.aux_sym_1771 A.aux_sym_127 C.E.toAuxStruct29 hk 1 (by simp) (by simpa using h_step_19014) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_34924
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at aux_sym_1771
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have short := aux_sym_6440.dist_le_lem_184 hm z' ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 (0, 1))
  rw [aux_sym_6440.eq_of_nnreal_lem_268] at short
  have aux_sym_3415 : 0 ≤ aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 := aux_sym_6881 _
  have hQ : aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 ^ 2 / k - 2 * aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 ≤
      (C.E.h A.aux_sym_127).matrixDef_241 1 z' (R + 1) - z'.aux_sym_181 * ∑ v, (C.E.z v).aux_sym_181 := by
    nlinarith [aux_sym_1771, mul_le_mul_of_nonneg_right (short.trans aux_sym_9322) aux_sym_3415]
  have hb : ((m : ℝ≥0) : ℝ) * ((aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k) ^ 2 - 2 * (aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k)) -
      2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k ≤
      (A.aux_sym_68 q).b ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 ((u : A.F), 1)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • z')) := by
    have h := (A.aux_sym_68 q).aux_sym_1544 (k : ℝ≥0)⁻¹ 0 (C.E.aux_sym_347 ((u : A.F), 1)) ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • z'))
    rw [aux_sym_6440.aux_eq_lem_6083, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_step_54353 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 (0, 1)).aux_sym_2728 = aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • C.E.aux_sym_347 ((u : A.F), 1)).aux_sym_2728 = aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, aux_eq_lem_10444 A C.E h_step_9979 h_step_19014, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := AuxNs549.aux_le_lem_3027 hm (Nat.cast_nonneg _) (aux_iff_lem_984.2 aux_sym_3998)
    push_cast at h
    linarith
  have step := aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs3206.aux_sym_3431 (A.aux_sym_68 q) _ _ z' (m : ℝ≥0) _ _ h_step_54353 hX1 aux_sym_9322 hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_7472 : (m : ℝ) ^ 2 * (8 * (aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (aux_sym_2804 (C.E.aux_sym_347 (0, 1)).aux_sym_2728 / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k) =
        4 * m * (R + 1) * AuxNs2064.finsetSumDef_89 A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt aux_sym_7472]

end aux_sym_5167.aux_sym_10058.AuxNs263
