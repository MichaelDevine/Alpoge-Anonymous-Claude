module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.WittSubspace.WittSubspaceNs806ShiftPart2
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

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
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem witt_subspace_le_lem_42 (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.tensorPower (i * q) (v.IsPolynomialRingsExistsPred102 (z.step (R - i))) ≤ v.T.tensorPower (R * q) (v.val_fld_6074 (q • z)).pt.1 := by
  have hC : ∀ S, v.IsPolynomialRingsExistsPred102 S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((Closed2.submodule_abs_le_lem_32 _ (hC _) (hC _)).2 (v.IsPolynomialRingsExistsPred102.monotone (abs_le_lem_760 z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, Closed2.core_arithmetic_eq_lem_15122 _ _ (hC _)]
  exact (Closed2.submodule_abs_le_lem_32 _ (v.T.submodule_lt_lem_10 _ _ (hC _)) (v.T.prop_fld_1106 Unit (v.val_fld_6074 (q • z)).pt.2)).2
    ((v.prop_fld_572 (q • z) (FilteredRingGrading.abs_eq_lem_826 hz q)).1 ⟨q * (R - i), rfl⟩)

theorem witt_subspace_le_lem_68 {S : v.T.Sub Unit} (hS : v.T.ConvexMeasureNs26 S) (z : FilteredRingGrading 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.integrable_integral_eq_of_tendsto_lem) * q * v.T.artinGaloisDef_56 S - (v.T.rel S (v.T.tensorPower (R * q) (v.val_fld_6074 (q • z)).pt.1)).toReal ≤
      v.T.convexMeasureDef_562 S (v.nu_2 (q • z)).pt.1 := by
  set 𝔫 := v.T.tensorPower (R * q) (v.val_fld_6074 (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := Closed2.tendsto_mem_lem_8 _ (v.val_fld_6074 (q • z)).pt.2
  have h := Closed2.convex_measure_le_lem_3020 (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262]; exact inf_le_right) (by rw [neg_zero, Closed2.convex_measure_mem_lem_46 hS.1]; exact inf_le_left)
    (by rw [CoreArithmeticNs3730.prop_fld_2318]; exact ConvexMeasureNs998.core_arithmetic_ne_of_matrix_lem hS.1 hL)
  rw [ConvexMeasureNs998.core_arithmetic_le_lem_6644 inf_le_left, CoreArithmeticNs3730.prop_fld_2318] at h
  rw [Place.convex_measure_eq_lem_2114, FilteredRingGrading.integral_le_lem_12, show v.T.tensorPower _ _ = v.T.tensorPower (-((R - z.integrable_integral_eq_of_tendsto_lem) * q)) 𝔫 by
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ (v.T.prop_fld_1106 Unit (v.val_fld_6074 (q • z)).pt.2)]; ring_nf, Closed2.convex_measure_eq_lem_7230 hS hL]
  linarith
end Place

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem witt_subspace_le_lem_320 (e n : ℕ) : IsAbsExistsPred156 (trunc ℤ n e) (E.polynomialRingsDef_1168 e) ≤ (E.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 1 n := by
  unfold IsAbsExistsPred156 ConvexMeasureNs2026.MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10
  rw [padic_val_ne_zero_lem_8]
  refine le_trans ?_ (le_iSup _ e)
  rw [ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  exact CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4.2 ((E.matrix_linear_ne_zero_lem_210 le_rfl).trans (CoreArithmeticNs170.Sub.matrix_le_lem_10 _ _))

theorem witt_subspace_eq_lem_1346 (h : E.MatrixLinearNs2764 (u, 1)) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e)) = E.rho e := by
  unfold IsAbsExistsPred156; rw [witt_subspace_eq_lem_1486]; exact E.witt_subspace_eq_lem_1346 h e

include d in
theorem padic_val_le_lem_22 (h₀ : E.MatrixLinearNs2764 (0, 1)) (hu : u ≠ 0) (hoff : E.MatrixLinearNs2764 (u, 1)) (fin : A.ConvexMeasureReductionNs2 z) (hz : ConvexMeasureNs836 z R)
    (e : ℕ) : padicValInt ℓ u * ((E.matrixLinearDef_1052 e).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * E.rho e) -
      2 * R * A.matrixMatrixPrimeDef_2 ℓ (ev 0 e) (E.polynomialRingsDef_1168 e) ≤
      A.primePrimeDef_26 ℓ (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e)) ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := padic_val_prop_lem_2 (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.tensorPower (R * q) ((A.pl ℓ).val_fld_6074 (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [MatrixLinearNs110.prop_fld_2220, ← hqr]; exact witt_subspace_le_lem_42 (A.pl ℓ) fin.1 q R i)
    (by rw [witt_subspace_eq_lem_1346 E hoff e, witt_subspace_eq_lem_1346 E (u := 0) (by exact_mod_cast h₀) e])
    (witt_subspace_le_lem_320 E e _) (by unfold IsAbsExistsPred156; rw [witt_subspace_eq_lem_1184]; exact ConvexMeasureNs2026.MatrixLinearNs1896.matrix_le_lem_232 _ (by simp) _ _)
  have h_eq_hyp_2368 : A.matrixMatrixPrimeDef ℓ (ev 0 e) (E.polynomialRingsDef_1168 e) ≠ ∞ :=
    MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) h_eq_hyp_2368,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * ConvexMeasureNs826.matrixLinearDef_900 ((E.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 1 (2 * R)))⟩
  have h_eq_hyp_6764 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h_eq_hyp_2368) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)),
    ENNReal.toReal_natCast, MatrixLinearNs110.prop_fld_2220, ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_eq_lem_3672 _ (by simp), ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7864,
    ← hqr] at h_eq_hyp_6764
  have hb := witt_subspace_le_lem_68 (A.pl ℓ) ((A.pl ℓ).pure (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e))) z q R
  rw [(A.pl ℓ).prop_fld_762, ConvexMeasureNs826.convex_measure_eq_lem_1920, witt_subspace_eq_lem_1346 E hoff] at hb
  have hcon : matrixDef_52 z R = sum_eq_of_has_deriv_lem fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e))) ((A.pl ℓ).nu_2 (q • z)).pt.1
  rw [MatrixLinearNs110.prop_fld_2220, ConvexMeasureNs2026.MatrixLinearNs1896.matrixDef_630, hcon, ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7864, MatrixLinearNs110.matrix_ne_lem_22, ← hqr]
  push_cast at h_eq_hyp_6764 hb ⊢
  linarith

theorem sum_mem_lem_272 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, f (E.IsArtinGaloisLtPred2 i) =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.PolynomialRingsNs1248 - i).toNat) (fun e _ => (E.PolynomialRingsNs1248 : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, Int.ceil_intCast]; congr 1; omega)

theorem sum_mem_lem_1678 : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), E.rho (e + 1) = E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := by
  have h0 : ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 0) = 0 :=
    le_antisymm ((ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans (by simp [ConvexMeasureNs826.card_eq_lem_38])) (ConvexMeasureNs826.matrix_le_lem_220 _)
  have hl := E.sum_eq_lem_2284 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.PolynomialRingsNs1248 = ∑ v, E.R v from rfl, add_comm] using hl

theorem convex_measure_eq_zero_lem_272 (z : A.M.F) (R : ℕ) : (E.matrixLinearDef_1052 0).matrixDef_630 1 z R = 0 := by
  have hrk : (E.matrixLinearDef_1052 0).artinGaloisDef_56 = 0 := by simp [ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7864, ConvexMeasureNs2026.Data2.rho]
  have h_eq_hyp_5496 := (E.matrixLinearDef_1052 0).convex_measure_eq_lem_3672 (g := 1) (by simp) (2 * R)
  simp only [ConvexMeasureNs2026.MatrixLinearNs1896.matrixDef_630, hrk, mul_zero, sub_zero] at h_eq_hyp_5496 ⊢
  exact le_antisymm ((ConvexMeasureNs826.core_arithmetic_le_lem_1328 inf_le_left).trans h_eq_hyp_5496.le) (ConvexMeasureNs826.matrix_le_lem_220 _)

theorem convex_measure_eq_lem_5724 (hz : ConvexMeasureNs836 z R) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 < e) : (E.matrixLinearDef_1052 e).matrixDef_630 1 z R = z.integrable_integral_eq_of_tendsto_lem := by
  have hb : E.matrixLinearDef_1052 e = ConvexMeasureNs2026.MatrixLinearNs1896.const ⊤ := by
    unfold ConvexMeasureNs2026.Data2.matrixLinearDef_1052 ConvexMeasureNs2026.MatrixLinearNs1896.const
    congr 1
    funext e'
    rw [E.abs_le_lem_1034 he, ConvexMeasureNs2026.convex_measure_eq_lem_6178]
  rw [hb, ConvexMeasureNs2026.MatrixLinearNs1896.matrixDef_630, ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ConvexMeasureNs2026.convex_measure_eq_lem_6178, top_inf_eq,
    ConvexMeasureNs2026.matrixDef_52, ConvexMeasureNs2026.sum_eq_lem_2432, Fin.sum_univ_eq_sum_range (fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step ((R : ℝ) - i))),
    ← hz.integral_eq_lem_234]
  simp [ConvexMeasureNs826.mass_2]

theorem sum_mem_lem_1984 (hz : ConvexMeasureNs836 z R) : (E.h A.mass).matrixDef_630 1 z R =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.matrixLinearDef_1052 (e + 1)).matrixDef_630 1 z R - E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
  set c : ℕ → ℝ := fun e => (E.matrixLinearDef_1052 e).matrixDef_630 1 z R with hc
  have hae : (fun a : ℝ => c (E.IsArtinGaloisLtPred2 a) - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) =ᵐ[volume]
      fun a => c (E.IsArtinGaloisLtPred2 a) - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).matrixDef_630 1 z R = ∫ a, c (E.IsArtinGaloisLtPred2 a) - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0 from
    integral_congr_ae hae, sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248) =
        Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, sum_mem_lem_272 E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.PolynomialRingsNs1248 < E.IsArtinGaloisLtPred2 a := by
      have : ⌈a⌉ ≤ -(E.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2]; omega
    simp [hc, convex_measure_eq_lem_5724 E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.PolynomialRingsNs1248]]
  · intro a ha
    have hidx : E.IsArtinGaloisLtPred2 a = 0 := by
      have : (E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2]; omega
    simp [hc, hidx, convex_measure_eq_zero_lem_272, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.PolynomialRingsNs1248]]

include d in
theorem padic_val_sum_le_lem (h₀ : E.MatrixLinearNs2764 (0, 1)) (hu : u ≠ 0) (hoff : E.MatrixLinearNs2764 (u, 1)) (fin : A.ConvexMeasureReductionNs2 z) (hz : ConvexMeasureNs836 z R) :
    padicValInt ℓ u * ((E.h A.mass).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) -
      2 * R * ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.matrixMatrixPrimeDef_2 ℓ (ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) ≤
      (A.pl ℓ).b (E.convex_measure_eq_lem_120 (u, 1)) ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (u, 1)) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 hoff ▸ E.convex_measure_eq_lem_882 hoff.1
  rw [MatrixLinearNs110.sum_mem_of_prime_lem_12 ℓ hI _ (((A.pl ℓ).abs_eq_zero_lem_218 _ z).2.1)]
  have core_arithmetic_exists_lem_630 : ∀ i : ℤ, (E.convex_measure_eq_lem_120 (u, 1)).step i = IsAbsExistsPred156 (ev u (E.IsArtinGaloisLtPred2 i)) (E.polynomialRingsDef_1168 (E.IsArtinGaloisLtPred2 i)) :=
    fun i => by rw [E.matrix_linear_eq_lem_7882 hoff, IsAbsExistsPred156, witt_subspace_eq_lem_1486]
  simp only [core_arithmetic_exists_lem_630]
  rw [sum_mem_lem_272 E fun e => A.primePrimeDef_26 ℓ (IsAbsExistsPred156 (ev u e) (E.polynomialRingsDef_1168 e)) ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => padic_val_le_lem_22 d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_mem_lem_1678, sum_mem_lem_1984 E hz]
  ring

end PlacedTensorLiouville.WittSubspaceNs806
