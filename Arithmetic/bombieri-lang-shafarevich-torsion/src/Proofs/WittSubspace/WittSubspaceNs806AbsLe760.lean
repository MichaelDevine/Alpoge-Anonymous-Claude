module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
public import Proofs.WittSubspace.WittSubspaceNs806Shift
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.WittSubspaceNs806
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2 ConvexMeasureNs2026 MatrixLinearNs110 CoreArithmeticNs3666

section Place
variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) {z : FilteredRingGrading 𝔏}

theorem abs_le_lem_760 (z : FilteredRingGrading 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [CoreArithmeticNs3666.zero_smul', NNReal.coe_zero, zero_mul, FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_left le_rfl]
    exact le_top
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem witt_subspace_le_lem_42 (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.tensorPower (i * q) (v.IsPolynomialRingsExistsPred102 (z.step (R - i))) ≤ v.T.tensorPower (R * q) (v.val_fld_6074 (q • z)).pt.1 := by
  have mem : ∀ S, v.IsPolynomialRingsExistsPred102 S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.prop_fld_572 _ (FilteredRingGrading.abs_eq_lem_826 hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, core_arithmetic_eq_lem_15122 _ _ (mem _),
    submodule_abs_le_lem_32 _ (v.T.submodule_lt_lem_10 _ _ (mem _)) (v.T.prop_fld_1106 _ (v.val_fld_6074 (q • z)).pt.2)]
  exact ((submodule_abs_le_lem_32 _ (mem _) (mem _)).2 (v.IsPolynomialRingsExistsPred102.mono (abs_le_lem_760 z q _))).trans h

theorem witt_subspace_le_lem_68 {S : v.T.Sub Unit} (hS : v.T.ConvexMeasureNs26 S) (z : FilteredRingGrading 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.integrable_integral_eq_of_tendsto_lem) * q * v.T.artinGaloisDef_56 S - (v.T.rel S (v.T.tensorPower (R * q) (v.val_fld_6074 (q • z)).pt.1)).toReal ≤
      v.T.convexMeasureDef_562 S (v.nu_2 (q • z)).pt.1 := by
  have hL := (v.val_fld_6074 (q • z)).pt.2
  have h_step_hyp_36930 := tendsto_mem_lem_8 (R * q) hL
  have h := convex_measure_le_lem_3020 hS h_step_hyp_36930 (φ := 0) (X := S ⊓ v.T.tensorPower (R * q) (v.val_fld_6074 (q • z)).pt.1)
    (inf_le_right.trans_eq (Closed2.matrix_mem_lem_262 _).symm) (by rw [neg_zero, convex_measure_mem_lem_46 hS.1]; exact inf_le_left)
    (by rw [v.T.prop_fld_2318]; exact ConvexMeasureNs998.core_arithmetic_ne_of_matrix_lem hS.1 h_step_hyp_36930)
  rw [ConvexMeasureNs998.core_arithmetic_le_lem_6644 inf_le_left, v.T.prop_fld_2318] at h
  rw [v.convex_measure_eq_lem_2114, FilteredRingGrading.integral_le_lem_12, show q * z.integrable_integral_eq_of_tendsto_lem = -((R - z.integrable_integral_eq_of_tendsto_lem) * q) + R * q by ring, core_arithmetic_eq_lem_15122 _ _ (v.T.prop_fld_1106 _ hL),
    convex_measure_eq_lem_7230 hS h_step_hyp_36930]
  linarith
end Place

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem witt_subspace_le_lem_320 (e n : ℕ) : IsAbsExistsPred156 (trunc ℤ n e) (E.polynomialRingsDef_1168 e) ≤ (E.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 1 n := by
  refine le_iSup_of_le e ?_
  rw [matrix_det_coeff_ne_zero_lem, matrix_eq_lem_2506, IsAbsExistsPred156, padic_val_ne_zero_lem_8]
  exact matrix_le_lem_6 _ (E.matrix_linear_ne_zero_lem_210 le_rfl)

theorem witt_subspace_eq_lem_1346 (h : E.MatrixLinearNs2764 (u, 1)) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e)) = E.rho e := by
  rw [IsAbsExistsPred156, witt_subspace_eq_lem_1486]
  exact E.witt_subspace_eq_lem_1346 h e

include d in
theorem padic_val_le_lem_22 (h₀ : E.MatrixLinearNs2764 (0, 1)) (hu : u ≠ 0) (hoff : E.MatrixLinearNs2764 (u, 1)) (fin : A.ConvexMeasureReductionNs2 z) (hz : ConvexMeasureNs836 z R)
    (e : ℕ) : padicValInt ℓ u * ((E.matrixLinearDef_1052 e).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * E.rho e) -
      2 * R * A.matrixMatrixPrimeDef_2 ℓ (ev 0 e) (E.polynomialRingsDef_1168 e) ≤
      A.primePrimeDef_26 ℓ (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e)) ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := padic_val_prop_lem_2 ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.tensorPower (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).val_fld_6074 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.prop_fld_2220]; exact witt_subspace_le_lem_42 (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.polynomialRingsDef_1168 e) (by rw [witt_subspace_eq_lem_1346 E hoff, witt_subspace_eq_lem_1346 E (by exact_mod_cast h₀)]) (witt_subspace_le_lem_320 E e _)
    (by rw [IsAbsExistsPred156, witt_subspace_eq_lem_1184]; exact (E.matrixLinearDef_1052 e).matrix_le_lem_232 det _ _)
  have h_eq_hyp_9448 := log_ne_zero_of_matrix_lem ℓ (d.summable (ev 0 e) _ (witt_subspace_le_lem_1076 E.toData2 E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 S)
  have val_fld_140 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_eq_hyp_9448,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 1 (2 * R)))⟩
  have artin_galois_eq_lem_4406 := ENNReal.toReal_mono val_fld_140 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top val_fld_140 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 val_fld_140).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← matrix_ne_lem_22, MatrixLinearNs1896.convex_measure_eq_lem_3672 _ det,
    E.matrix_linear_eq_lem_7864] at artin_galois_eq_lem_4406
  have low := witt_subspace_le_lem_68 (A.pl ℓ) (A.prop_fld_224 ℓ (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e))).1 z (padicValInt ℓ u) R
  rw [(A.prop_fld_224 ℓ _).2, witt_subspace_eq_lem_1346 E hoff] at low
  rw [MatrixLinearNs1896.matrixDef_630, matrixDef_52, E.matrix_linear_eq_lem_7864, primePrimeDef_26]
  push_cast at artin_galois_eq_lem_4406 low
  linarith

theorem sum_mem_lem_272 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, f (E.IsArtinGaloisLtPred2 i) =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.PolynomialRingsNs1248 - i).toNat) (fun e => E.PolynomialRingsNs1248 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_mem_lem_1678 : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), E.rho (e + 1) = E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := by
  have abs_le_lem_2164 := E.sum_eq_lem_2284 0
  have zero : ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 0) = 0 := by rw [matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  rw [zero_add (2 * E.PolynomialRingsNs1248)] at abs_le_lem_2164
  refine (Finset.sum_range_sub (fun e => ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) _).trans ?_
  rw [zero, abs_le_lem_2164, A.mass, Finset.sum_add_distrib]
  simp [Data2.PolynomialRingsNs1248, add_comm]

theorem convex_measure_eq_zero_lem_272 (z : A.M.F) (R : ℕ) : (E.matrixLinearDef_1052 0).matrixDef_630 1 z R = 0 := by
  have e : E.matrixLinearDef_1052 0 = MatrixLinearNs1896.const ⊥ := MatrixLinearNs1896.ext (funext fun e' => (E.matrix_linear_eq_lem_8132 e').trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e').symm)
  rw [e, MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), MatrixLinearNs1896.convex_measure_eq_zero_lem_842, matrix_linear_eq_lem_10586, bot_inf_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
    mul_zero, sub_zero]

theorem convex_measure_eq_lem_5724 (hz : ConvexMeasureNs836 z R) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 < e) : (E.matrixLinearDef_1052 e).matrixDef_630 1 z R = z.integrable_integral_eq_of_tendsto_lem := by
  have top : E.matrixLinearDef_1052 e = MatrixLinearNs1896.const ⊤ := MatrixLinearNs1896.ext (funext fun e' => (E.abs_le_lem_1034 he e').trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e').symm)
  rw [top, MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), MatrixLinearNs1896.convex_measure_eq_zero_lem_842, convex_measure_eq_lem_6178, top_inf_eq, matrixDef_52, sum_eq_lem_2432,
    Fin.sum_univ_eq_sum_range fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)), ← hz.integral_eq_lem_234, ConvexMeasureNs826.mass_2, add_sub_cancel_right]

theorem sum_mem_lem_1984 (hz : ConvexMeasureNs836 z R) : (E.h A.mass).matrixDef_630 1 z R =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.matrixLinearDef_1052 (e + 1)).matrixDef_630 1 z R - E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
  have ae : (fun a : ℝ => (E.matrixLinearDef_1052 (E.IsArtinGaloisLtPred2 a)).matrixDef_630 1 z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) =ᵐ[volume]
      fun a => (E.matrixLinearDef_1052 (E.IsArtinGaloisLtPred2 a)).matrixDef_630 1 z R - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, (if (i : ℝ) ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0) = E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
    have : (Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_mem_lem_272 E fun e => (E.matrixLinearDef_1052 e).matrixDef_630 1 z R]
  · simp only [div_one, one_mul, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [convex_measure_eq_lem_5724 E hz (by rw [Data2.IsArtinGaloisLtPred2]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.IsArtinGaloisLtPred2 a = 0 by rw [Data2.IsArtinGaloisLtPred2]; omega, convex_measure_eq_zero_lem_272,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem padic_val_sum_le_lem (h₀ : E.MatrixLinearNs2764 (0, 1)) (hu : u ≠ 0) (hoff : E.MatrixLinearNs2764 (u, 1)) (fin : A.ConvexMeasureReductionNs2 z) (hz : ConvexMeasureNs836 z R) :
    padicValInt ℓ u * ((E.h A.mass).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) -
      2 * R * ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 ℓ (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) ≤
      (A.pl ℓ).b (E.convex_measure_eq_lem_120 (u, 1)) ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have convexMeasureDef_462 := E.convex_measure_eq_lem_882 hoff.1
  rw [E.convex_measure_ne_zero_lem_170 hoff] at convexMeasureDef_462
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.PolynomialRingsNs1248)) =>
    padic_val_le_lem_22 d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [sum_mem_of_prime_lem_12 ℓ convexMeasureDef_462 _ ((A.pl ℓ).abs_eq_zero_lem_218 _ 0).2.1]
  simp only [E.matrix_linear_eq_lem_7882 hoff, ← witt_subspace_eq_lem_1486]
  rw [sum_mem_lem_272 E fun e => A.primePrimeDef_26 ℓ (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e)) _, sum_mem_lem_1984 E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mem_lem_1678]
  ring

end PlacedTensorLiouville.WittSubspaceNs806
