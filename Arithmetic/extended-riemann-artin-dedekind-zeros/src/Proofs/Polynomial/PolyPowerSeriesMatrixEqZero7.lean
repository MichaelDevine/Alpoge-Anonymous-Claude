module

public import Proofs.Polynomial.PolyPowerSeriesMatrix8

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs2634

section Node

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem power_series_coeff_eq_zero_of_poly_lem_2 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : aux_sym_198 F a aux_sym_3836 = (Polynomial.X - C (auxDef_2029 F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (aux_sym_10313 F a w aux_sym_3836) = 0) ∧
      PowerSeries.coeff o (aux_sym_10313 F a w aux_sym_3836) =
        B.eval (auxDef_2029 F a w) / (polyProdDef F).eval (auxDef_2029 F a w) ^ (2 * F.aux_sym_7579) := by
  have aux_sym_8036 := eval_ne_zero_lem_29 F ha hu
  have h_step_17208 : PowerSeries.constantCoeff (shift (auxDef_2029 F a w) (polyProdDef F ^ (2 * F.aux_sym_7579))) =
      (polyProdDef F).eval (auxDef_2029 F a w) ^ (2 * F.aux_sym_7579) := by
    rw [aux_eq_lem_16119, eval_pow]
  have h_step_37183 : IsUnit (shift (auxDef_2029 F a w) (polyProdDef F ^ (2 * F.aux_sym_7579))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [h_step_17208]; exact (pow_ne_zero _ aux_sym_8036).isUnit)
  have aux_sym_8526 : shift (auxDef_2029 F a w) (polyProdDef F ^ (2 * F.aux_sym_7579)) * aux_sym_10313 F a w aux_sym_3836 =
      PowerSeries.X ^ o * shift (auxDef_2029 F a w) B := by
    rw [← aux_eq_lem_12111 F ha hu, hB, map_mul, map_pow, poly_power_series_eq_lem_3, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ aux_sym_10313 F a w aux_sym_3836 := h_step_37183.dvd_mul_left.1 ⟨_, aux_sym_8526⟩
  have h2 : shift (auxDef_2029 F a w) (polyProdDef F ^ (2 * F.aux_sym_7579)) * G = shift (auxDef_2029 F a w) B := by
    rw [hG, mul_left_comm] at aux_sym_8526
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) aux_sym_8526
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ aux_sym_8036)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, h_step_17208, aux_eq_lem_16119] at h3
    rw [← h3, mul_comm]

theorem finset_card_eq_lem_8 (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.aux_decl_47 c m = F.aux_decl_47 c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.aux_decl_47 c m = F.aux_decl_47 c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [AuxNs5834.aux_decl_47, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem finset_eval_ne_of_poly_lem {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : aux_sym_198 F a aux_sym_3836 = (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) * q) :
    sumDef_149 F a (F.aux_decl_47 c n) (n / k) aux_sym_3836 =
      (∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
          (F.aux_sym_9993 a c m).eval (auxDef_2029 F a (F.aux_decl_47 c n))) /
        (polyProdDef F).eval (auxDef_2029 F a (F.aux_decl_47 c n)) ^ (2 * F.aux_sym_7579) * q.eval (auxDef_2029 F a (F.aux_decl_47 c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m = F.aux_decl_47 c n), F.aux_sym_9993 a c m =
      (C (a : ℚ) * (Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n)))) ^ (n / k) := by
    rw [← finset_card_eq_lem_8 F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [poly_eq_lem_74 F ha, (Finset.mem_filter.1 hm).2]
  have hB : aux_sym_198 F a aux_sym_3836 = (Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
        F.aux_sym_9993 a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.aux_decl_47 c m = F.aux_decl_47 c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (power_series_coeff_eq_zero_of_poly_lem_2 F ha (hu _) aux_sym_3836 hB).2
  rw [power_series_coeff_eq_lem_4 F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem coeff_eq_of_poly_lem_7 {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    sumDef_170 (fun i : Fin e => q.coeff i) = q := by
  rw [sumDef_170, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end AuxNs2634

namespace AuxNs5834

open AuxNs2634

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem matrix_finset_eq_zero_lem_2 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.aux_sym_7579))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
            |((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.aux_decl_47 c n) v : ℤ) : ℚ)| ^ (-((2 * F.aux_sym_7579 : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.aux_sym_7579) - n) → ℚ) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ),
        (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a).mulVec aux_sym_3836 =
            (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))).mulVec f →
          (∀ m : Fin (k * (2 * F.aux_sym_7579)), (m : ℕ) < n → (F.aux_decl_172 a c).mulVec aux_sym_3836 m = 0) ∧
            (F.aux_decl_172 a c).mulVec aux_sym_3836 n = lam * (aux_sym_8762 (F.auxDef_14031 a (F.aux_decl_47 c n)) (k * (2 * F.aux_sym_7579) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
        ((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.aux_decl_47 c n) v : ℤ) : ℚ) ^ (-((2 * F.aux_sym_7579 : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f aux_sym_3836 hf
  have hP : aux_sym_198 F a aux_sym_3836 = (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) * sumDef_170 f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.aux_sym_7579)
    · have := congrFun hf ⟨r, hr⟩
      rwa [matrix_coeff_eq_lem_3, matrix_coeff_eq_of_poly_lem] at this
    · have h1 := poly_lt_lem_10 F a aux_sym_3836
      have h2 := poly_lt_lem_31 (by omega : 1 ≤ k * (2 * F.aux_sym_7579) - n) f
      have h3 := poly_finset_eq_lem_11 F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [matrix_eq_lem_140]
    have h_step_31253 : aux_sym_198 F a aux_sym_3836 = (∏ i ∈ Finset.range (m : ℕ), F.aux_sym_9993 a c i) *
        (F.aux_sym_9993 a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.aux_sym_9993 a c i) * sumDef_170 f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [finset_eval_ne_of_poly_lem F ha' hu c aux_sym_3836 (m : ℕ) _ h_step_31253]
    simp [eval_eq_lem_63 F ha']
  · rw [matrix_eq_lem_140, finset_eval_ne_of_poly_lem F ha' hu c aux_sym_3836 n _ hP]
    have aux_sym_2202 : F.auxDef_14031 a (F.aux_decl_47 c n) =
        ((((a : ℤ) * F.node (F.aux_decl_47 c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.aux_decl_47 c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        auxDef_2029 F a (F.aux_decl_47 c n) := by
      simp only [auxDef_2029]
      push_cast
      field_simp
    rw [aux_sym_2202, matrix_eval_eq_lem_3 (by push_cast; exact ha'), hs, eval_prod_eq_lem_2 F ha']
    have hU : ∏ v, ((F.u a (F.aux_decl_47 c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.aux_decl_47 c m = F.aux_decl_47 c n)
      simp only [← ne_eq] at this
      rw [finset_card_eq_lem_8, Finset.card_range] at this
      omega
    have h_step_8352 : ∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
        (F.aux_sym_9993 a c m).eval (auxDef_2029 F a (F.aux_decl_47 c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n),
            ((F.node (F.aux_decl_47 c n) - F.node (F.aux_decl_47 c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [eval_eq_lem_63 F ha']; push_cast; ring
    have aux_sym_2075 : ∏ v, ((F.u a (F.aux_decl_47 c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.aux_decl_47 c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.aux_sym_7579) := n.isLt
    have h_step_6258 : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have aux_sym_5406 : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.aux_sym_7579) /
          (a : ℚ) ^ (k * (2 * F.aux_sym_7579) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [h_step_8352, aux_sym_2075, Finset.prod_zpow, aux_sym_5406, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem matrix_finset_mem_lem_3 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.aux_sym_7579)) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.aux_sym_7579)), (m : ℕ) < n → (F.aux_decl_172 a c).mulVec aux_sym_3836 m = 0) :
    ∃ f : Fin (k * (2 * F.aux_sym_7579) - n) → ℚ, (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a).mulVec aux_sym_3836 =
      (polyMatrixCoeffDef_3 (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) (k * (2 * F.aux_sym_7579) - n) (k * (2 * F.aux_sym_7579))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], aux_sym_198 F a aux_sym_3836 = (∏ m ∈ Finset.range n', F.aux_sym_9993 a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨aux_sym_198 F a aux_sym_3836, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [matrix_eq_lem_140, finset_eval_ne_of_poly_lem F ha' hu c aux_sym_3836 n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.aux_decl_47 c m ≠ F.aux_decl_47 c n'),
          (F.aux_sym_9993 a c m).eval (auxDef_2029 F a (F.aux_decl_47 c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [eval_eq_lem_63 F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have aux_sym_2439 : q.IsRoot (auxDef_2029 F a (F.aux_decl_47 c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (eval_ne_zero_lem_29 F ha' (hu _))))
        · exact h1
      have aux_sym_2075 := mul_divByMonic_eq_iff_isRoot.2 aux_sym_2439
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, poly_eq_lem_74 F ha']
      conv_lhs => rw [← aux_sym_2075]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases aux_sym_2439 : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [matrix_coeff_eq_lem_3, hq, aux_sym_2439, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have aux_sym_8921 : q.natDegree < k * (2 * F.aux_sym_7579) - n := by
      have h1 := poly_lt_lem_10 F a aux_sym_3836
      rw [hq, natDegree_mul (finset_prod_ne_zero_lem_2 F ha' c n) aux_sym_2439, poly_finset_eq_lem_11 F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [matrix_coeff_eq_lem_3, matrix_coeff_eq_of_poly_lem, coeff_eq_of_poly_lem_7 aux_sym_8921, hq]

end AuxNs5834

end aux_sym_10207.aux_sym_4778
