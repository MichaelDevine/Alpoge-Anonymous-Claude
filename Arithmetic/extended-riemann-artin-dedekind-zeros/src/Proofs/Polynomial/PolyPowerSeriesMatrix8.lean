module

public import Proofs.Polynomial.PolyMatrix3

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs2634

def powerSeriesDef_5 (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem power_series_eq_lem_11 {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * powerSeriesDef_5 t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, powerSeriesDef_5, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem power_series_coeff_lem (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (powerSeriesDef_5 t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [powerSeriesDef_5, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def sumDef_170 {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem poly_lt_lem_31 {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (sumDef_170 f).natDegree < e := by
  by_cases h : sumDef_170 f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem matrix_coeff_eq_of_poly_lem (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (polyMatrixCoeffDef_3 q e e').mulVec f r = (q * sumDef_170 f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, polyMatrixCoeffDef_3, sumDef_170, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem matrix_eval_eq_lem_3 {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (aux_sym_8762 (x, y) e).mulVec f () = y ^ (e - 1) * (sumDef_170 f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, aux_sym_8762, sumDef_170, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

def polyFinsetProdDef_2 (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def polyProdDef : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem poly_eq_lem_16 (v : Fin k) : polyProdDef F = (Polynomial.X - C (F.node v : ℚ)) * polyFinsetProdDef_2 F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def aux_sym_198 (a : ℕ) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) : ℚ[X] :=
  ∑ aux_sym_10603 : Fin (2 * F.aux_sym_7579) × Fin k, C ((a : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 : ℕ) : ℤ)) * aux_sym_3836 aux_sym_10603) *
    ((Polynomial.X - C (F.node aux_sym_10603.2 : ℚ)) ^ (aux_sym_10603.1 : ℕ) * polyFinsetProdDef_2 F aux_sym_10603.2 ^ (2 * F.aux_sym_7579))

theorem matrix_coeff_eq_lem_3 (a : ℕ) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) (r : Fin (k * (2 * F.aux_sym_7579))) :
    (aux_sym_9362 ℚ F.AuxNs51 * F.aux_sym_235 a).mulVec aux_sym_3836 r = (aux_sym_198 F a aux_sym_3836).coeff r := by
  have aux_sym_5060 : ∀ aux_sym_10603 : Fin (2 * F.aux_sym_7579) × Fin k,
      (((Polynomial.X - C (F.node aux_sym_10603.2)) ^ (aux_sym_10603.1 : ℕ) * F.polyFinsetProdDef_3 aux_sym_10603.2 ^ (2 * F.aux_sym_7579) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node aux_sym_10603.2 : ℚ)) ^ (aux_sym_10603.1 : ℕ) * polyFinsetProdDef_2 F aux_sym_10603.2 ^ (2 * F.aux_sym_7579) := by
    intro aux_sym_10603
    simp [AuxNs5834.polyFinsetProdDef_3, polyFinsetProdDef_2, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.aux_sym_235 a).mulVec aux_sym_3836 = fun aux_sym_10603 => (a : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 : ℕ) : ℤ)) * aux_sym_3836 aux_sym_10603 := by
    funext aux_sym_10603
    simp [AuxNs5834.aux_sym_235, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, aux_sym_198, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun aux_sym_10603 _ => ?_
  rw [← aux_sym_5060 aux_sym_10603, coeff_map]
  simp only [aux_sym_9362, Matrix.map_apply, AuxNs5834.AuxNs51, Matrix.of_apply, eq_intCast]
  ring

theorem poly_lt_lem_10 (a : ℕ) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) :
    (aux_sym_198 F a aux_sym_3836).natDegree < k * (2 * F.aux_sym_7579) := by
  have hpi : ∀ v, (polyFinsetProdDef_2 F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.fld_2981
  have hk := F.two_le
  have hle : (aux_sym_198 F a aux_sym_3836).natDegree ≤ (2 * F.aux_sym_7579 - 1) + 2 * F.aux_sym_7579 * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun aux_sym_10603 _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi aux_sym_10603.2))
  have h2 : k * (2 * F.aux_sym_7579) = 2 * F.aux_sym_7579 * (k - 1) + 2 * F.aux_sym_7579 := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.aux_sym_7579 * (k - 1) = M at hle ⊢
  omega

def auxDef_2029 (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem poly_eq_lem_74 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.aux_sym_9993 a c m = C (a : ℚ) * (Polynomial.X - C (auxDef_2029 F a (F.aux_decl_47 c m))) := by
  rw [AuxNs5834.aux_sym_9993, auxDef_2029, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem eval_eq_lem_63 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.aux_sym_9993 a c m).eval (auxDef_2029 F a w) = a * ((F.node w : ℚ) - F.node (F.aux_decl_47 c m)) := by
  rw [AuxNs5834.aux_sym_9993, auxDef_2029]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem poly_finset_eq_lem_11 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.aux_sym_9993 a c m).natDegree = 1 := fun m _ => by
      rw [poly_eq_lem_74 F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [poly_eq_lem_74 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem finset_prod_ne_zero_lem_2 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.aux_sym_9993 a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [poly_eq_lem_74 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem aux_eq_lem_10660 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    auxDef_2029 F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [auxDef_2029, AuxNs5834.u]
  push_cast
  field_simp
  ring

theorem eval_prod_eq_lem_2 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (polyProdDef F).eval (auxDef_2029 F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [polyProdDef, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, aux_eq_lem_10660 F ha]

theorem eval_ne_zero_lem_29 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (polyProdDef F).eval (auxDef_2029 F a w) ≠ 0 := by
  rw [eval_prod_eq_lem_2 F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem aux_lem_30880 (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem power_series_eq_lem_26 (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [aux_lem_30880, taylor_C, Polynomial.coe_C]

theorem poly_power_series_eq_lem_3 (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, power_series_eq_lem_26, aux_lem_30880, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem aux_eq_lem_16119 (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [aux_lem_30880, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def sumDef_149 (a : ℕ) (w : Fin k) (o : ℕ) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) : ℚ :=
  ∑ aux_sym_10603 : Fin (2 * F.aux_sym_7579) × Fin k, (-1 : ℚ) ^ o * ((2 * F.aux_sym_7579 - aux_sym_10603.1 + o - 1).choose o : ℚ) *
    (F.u a w aux_sym_10603.2 : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 + o : ℕ) : ℤ)) * aux_sym_3836 aux_sym_10603

theorem matrix_eq_lem_140 (a : ℕ) (c : Fin k) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ)
    (n : Fin (k * (2 * F.aux_sym_7579))) : (F.aux_decl_172 a c).mulVec aux_sym_3836 n = sumDef_149 F a (F.aux_decl_47 c n) (n / k) aux_sym_3836 := by
  simp only [Matrix.mulVec, dotProduct, AuxNs5834.aux_decl_172, Matrix.of_apply, sumDef_149]

def aux_sym_10313 (a : ℕ) (w : Fin k) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ aux_sym_10603 : Fin (2 * F.aux_sym_7579) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 : ℕ) : ℤ)) * aux_sym_3836 aux_sym_10603) *
    powerSeriesDef_5 ((F.u a w aux_sym_10603.2 : ℚ) / a) (2 * F.aux_sym_7579 - aux_sym_10603.1)

theorem power_series_coeff_eq_lem_4 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (aux_sym_10313 F a w aux_sym_3836) = (a : ℚ) ^ o * sumDef_149 F a w o aux_sym_3836 := by
  rw [aux_sym_10313, map_sum, sumDef_149, Finset.mul_sum]
  refine Finset.sum_congr rfl fun aux_sym_10603 _ => ?_
  have hi : 1 ≤ 2 * F.aux_sym_7579 - aux_sym_10603.1 := by omega
  have aux_sym_5406 : (a : ℚ) ^ (-((2 * F.aux_sym_7579 - aux_sym_10603.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.aux_sym_7579 - aux_sym_10603.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, power_series_coeff_lem _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← aux_sym_5406]
  ring

theorem eq_of_power_series_lem_29 (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem aux_eq_lem_12111 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (aux_sym_3836 : Fin (2 * F.aux_sym_7579) × Fin k → ℚ) :
    shift (auxDef_2029 F a w) (aux_sym_198 F a aux_sym_3836) = shift (auxDef_2029 F a w) (polyProdDef F ^ (2 * F.aux_sym_7579)) * aux_sym_10313 F a w aux_sym_3836 := by
  rw [aux_sym_198, map_sum, aux_sym_10313, Finset.mul_sum]
  refine Finset.sum_congr rfl fun aux_sym_10603 _ => ?_
  have ht : (F.u a w aux_sym_10603.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu aux_sym_10603.2)) ha
  have key := power_series_eq_lem_11 ht (2 * F.aux_sym_7579 - aux_sym_10603.1)
  rw [poly_eq_lem_16 F aux_sym_10603.2]
  simp only [map_mul, map_pow, poly_power_series_eq_lem_3, power_series_eq_lem_26, aux_eq_lem_10660 F ha]
  exact eq_of_power_series_lem_29 _ _ _ _ (by omega) key

end Node

end AuxNs2634

end aux_sym_10207.aux_sym_4778
