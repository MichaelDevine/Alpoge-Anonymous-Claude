module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs844CombinatoricsGraphEq

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2234

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048 ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.CombinatoricsGraphNs844
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem matrix_det_eq_lem_380 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem matrix_eq_of_det_lem_10 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def submodulePrimeAbsDef (E : h.ArtinGaloisNs1830 k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.submoduleZmodDef_2 v 0 1), algebraMap (𝓞 L) L (E.submoduleZmodDef_2 v 0 0))

theorem artin_galois_prop_lem_2156 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (artin_galois_le_lem_2990 k 1)) :
    (toF (𝔽 := L) (ArtinGaloisStruct2 E 1) * toF (𝔽 := L) (matrix_det_ne_zero_of_lin_indep_lem_4 E 1)) (v, i) m =
      coeffSumDef_4 (primeZmodPrimeDef E ^ ((artin_galois_le_lem_2990 k 1 - 1 - m) / k) * X ^ (m : ℕ)) (artin_galois_le_lem_2990 k 1 - 1) (submodulePrimeAbsDef E v) := by
  have hk : artin_galois_le_lem_2990 k 1 - 1 + 1 = artin_galois_le_lem_2990 k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, coeffSumDef_4, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, ArtinGaloisStruct2, matrix_det_ne_zero_of_lin_indep_lem_4, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, ConvexMeasureNs2026.matrixMatrixDef_274, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [matrix_det_eq_lem_380 _ (E.one v), matrix_eq_of_det_lem_10 _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [submodulePrimeAbsDef, map_mul, map_pow, map_neg, hcoe]
  ring

theorem artin_galois_prop_lem_124 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (artin_galois_le_lem_2990 k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (ArtinGaloisStruct2 E 1) * toF (𝔽 := L) (matrix_det_ne_zero_of_lin_indep_lem_4 E 1)) (v, i) m = 0 := by
  rw [artin_galois_prop_lem_2156 E v i hi m]
  have hj : (artin_galois_le_lem_2990 k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [artin_galois_le_lem_2990]; omega) (by simp only [artin_galois_le_lem_2990]; omega)
  have e : artin_galois_le_lem_2990 k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (artin_galois_le_lem_2990 k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, artin_galois_le_lem_2990]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ artin_galois_le_lem_2990 k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [artin_galois_le_lem_2990]; omega)
  rw [hj, pow_one, e, show primeZmodPrimeDef E = ∏ w, (C (E.submoduleZmodDef_2 w 0 0) * X + C (E.submoduleZmodDef_2 w 0 1)) from rfl,
    card_prod_mem_of_nat_deg_lem _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [submodulePrimeAbsDef, hcoe]
  ring

theorem artin_galois_prop_lem_614 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (artin_galois_le_lem_2990 k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (ArtinGaloisStruct2 E 1) * toF (𝔽 := L) (matrix_det_ne_zero_of_lin_indep_lem_4 E 1)) (v, i) m =
      (submodulePrimeAbsDef E v).1 ^ (m : ℕ) * (submodulePrimeAbsDef E v).2 ^ (artin_galois_le_lem_2990 k 1 - 1 - m) := by
  rw [artin_galois_prop_lem_2156 E v i hi m]
  have h_lt_hyp_2150 := m.isLt
  have hj : (artin_galois_le_lem_2990 k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [artin_galois_le_lem_2990] at *; omega)
  rw [hj, pow_zero, one_mul, combinatorics_graph_eq_lem_360 _ _ (by omega)]

theorem artin_galois_eq_zero_of_sum_lem_8 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (x : Fin (artin_galois_le_lem_2990 k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (artin_galois_le_lem_2990 k 1), (if (m : ℕ) < k then (0 : L) else
      (submodulePrimeAbsDef E v).1 ^ (m : ℕ) * (submodulePrimeAbsDef E v).2 ^ (artin_galois_le_lem_2990 k 1 - 1 - m)) • x m = 0)
    (m : Fin (artin_galois_le_lem_2990 k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have h_lt_hyp_2150 : (m : ℕ) < 2 * k := by have := m.isLt; simpa [artin_galois_le_lem_2990] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.submoduleZmodDef_2 v 0 1) ≠ 0 := by
    intro v core_arithmetic_eq_lem_15176
    apply h₀.2 v
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, toF, Matrix.map_apply, core_arithmetic_eq_lem_15176, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (submodulePrimeAbsDef E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (submodulePrimeAbsDef E v).2 / (submodulePrimeAbsDef E v).1 := by
    intro v w hvw
    by_contra coeff_ne_zero_of_val_lem
    apply E.IsMatrixLePred24 coeff_ne_zero_of_val_lem
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [submodulePrimeAbsDef] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := artin_galois_le_lem_2990 k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (artin_galois_le_lem_2990 k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have core_arithmetic_eq_lem_15176 := congrArg φ (hx v)
      rw [map_sum, map_zero] at core_arithmetic_eq_lem_15176
      simp only [map_smul, smul_eq_mul] at core_arithmetic_eq_lem_15176
      have h_le_hyp_5800 : (submodulePrimeAbsDef E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left h_le_hyp_5800
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) core_arithmetic_eq_lem_15176
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, artin_galois_le_lem_2990] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, artin_galois_le_lem_2990] at *; omega)
  have h_step_hyp_40776 : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ coeff_ne_zero_of_val_lem
      rw [if_neg]
      intro heq
      apply coeff_ne_zero_of_val_lem
      ext
      have := m'.isLt
      simp only [hN, artin_galois_le_lem_2990] at *
      omega
    · simp
  rw [← h_step_hyp_40776, hQ, coeff_zero]

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2234
