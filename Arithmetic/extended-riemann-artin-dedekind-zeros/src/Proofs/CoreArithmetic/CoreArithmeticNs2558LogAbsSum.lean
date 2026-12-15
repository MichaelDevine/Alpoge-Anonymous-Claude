module

public import Proofs.CoreArithmetic.CoreArithmeticNs2558CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1810MatrixAbsProd
public import Proofs.ConvexMeasure.CoreArithmeticNs1810SumMemMatrix
public import Proofs.WittSubspace.CoreArithmeticNs1810PadicLogLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem log_abs_sum_ne_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.IsMatrixAbsProdNeZeroPred a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
        Real.log |((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℝ)| -
      ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
      |((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.coreArithmeticDef_12 c n) ≠ F.node (F.coreArithmeticDef_12 c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold WittSubspaceNs1028.IsMatrixAbsProdNeZeroPred
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem log_abs_sum_ne_lem_2 (d : ConvexMeasureNs62 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log a +
        F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
          Real.log |((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| * F.ackermannBound v n ≤
      F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log (F.IsMatrixAbsProdNeZeroPred a c n) +
        A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) := by
  have he1 : 1 ≤ k * (2 * F.MatrixLinearNs1918) - (n : ℕ) := by have := n.2; omega
  have matrix_linear_eq_lem_6442 : k * (2 * F.MatrixLinearNs1918) - (n : ℕ) ≤ 2 * F.E.PolynomialRingsNs1248 :=
    calc k * (2 * F.MatrixLinearNs1918) - (n : ℕ) ≤ k * (2 * F.MatrixLinearNs1918) := Nat.sub_le _ _
      _ = 2 * F.E.PolynomialRingsNs1248 := by rw [combinatorics_graph_eq_lem_4562]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := padic_val_log_le_of_coprime_lem d F.E (coprime_ne_zero_lem_12 F a (F.coreArithmeticDef_12 c n))
    (matrix_linear_prop_lem_1208 F ha hu (F.coreArithmeticDef_12 c n)) he1 matrix_linear_eq_lem_6442
  have hρ : (F.E.matrixLinearDef_1052 (k * (2 * F.MatrixLinearNs1918) - n)).artinGaloisDef_56 = F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) :=
    F.E.toData2.matrix_linear_eq_lem_7864 _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have h_exp_le_hyp_16 : ∀ v, ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) - F.ackermannBound v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.witt_subspace_eq_lem_1032 v, hρ] at h
    simp only [WittSubspaceNs1028.ackermannBound]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| *
      (((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) - F.ackermannBound v n) ≤
      A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_exp_le_hyp_16 v) (hlu v)) ?_
    simpa only [core_arithmetic_eq_lem_14696] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| *
      (((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) - F.ackermannBound v n) =
      ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * ∑ v, Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℝ)| * F.ackermannBound v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [log_abs_sum_ne_lem F ha hu c n]
  rw [hsplit] at hsum
  linarith

def IsLogAbsSumNeZeroPred2 (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * F.MatrixLinearNs596 w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.ackermannBound v n

theorem log_le_lem_1340 (d : ConvexMeasureNs62 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) :
    IsLogAbsSumNeZeroPred2 F a n (F.coreArithmeticDef_12 c n) ≤
      F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) * Real.log (F.IsMatrixAbsProdNeZeroPred a c n) +
        A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)) (F.E.polynomialRingsDef_1168 (k * (2 * F.MatrixLinearNs1918) - n)) := by
  have artin_galois_le_lem_3434 := log_abs_sum_ne_lem_2 F d ha hu c n
  set w := F.coreArithmeticDef_12 c n with hw
  have h_lt_hyp_894 : 0 ≤ F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) := convex_measure_le_lem_266 F (matrix_linear_prop_lem_1208 F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.MatrixLinearNs596 w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ w),
      Real.log |((F.node w - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℝ)| := by
    rw [log_abs_sum_mem_lem_4, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.coreArithmeticDef_12 c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have coeff_ne_zero_of_val_lem : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 coeff_ne_zero_of_val_lem))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ w)).filter (fun m => F.coreArithmeticDef_12 c m = y)).card =
        ((Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.card_le_lem_476 c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.ackermannBound v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.ackermannBound v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [WittSubspaceNs1028.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 =>
      mul_le_mul_of_nonneg_right (F.log_abs_le_lem_26 ha (Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176).symm) (F.sqrt_le_lem_72 v n)
  have hi' := mul_le_mul_of_nonneg_left hi h_lt_hyp_894
  unfold IsLogAbsSumNeZeroPred2
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558
