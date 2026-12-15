module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffDvd
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEq2208

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix Closed2

theorem witt_subspace_le_lem_362 {T : Closed2} {S n : T.toCoreArithmeticNs170.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) :
    T.convexMeasureDef_562 S n - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_eq_lem_90 hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.tensorPower (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [convex_measure_mem_lem_46 hS.1, convex_measure_mem_lem_46 convex_measure_le_lem_3976] using ConvexMeasureNs998.convex_measure_eq_lem_1074 hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := convex_measure_mem_lem_230 hS hn φ
  obtain ⟨h2, e2⟩ := convex_measure_mem_lem_230 hS ConvexMeasureNs998.core_arithmetic_le_lem_4830 φ
  rw [inf_comm, hP, ConvexMeasureNs998.core_arithmetic_eq_zero_lem_164, ConvexMeasureNs1682.convex_measure_eq_zero_lem_570] at e2
  have h3 := T.convex_measure_le_lem_2880 T.o (n ⊔ S) (T.tensorPower (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (ConvexMeasureNs1682.matrix_eq_zero_lem_186 ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at *
  have := ENNReal.toReal_mono (ConvexMeasureNs998.core_arithmetic_ne_lem_6 (ConvexMeasureNs998.core_arithmetic_ne_of_matrix_lem (T.prop_fld_1106 _ ConvexMeasureNs998.core_arithmetic_le_lem_4830) hn)
    ((T.convex_measure_eq_zero_lem_766 le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : MatrixLinearNs110} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def polynomial_rings_ne_zero_of_matrix_abs_lem (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toCoreArithmeticNs170.Sub Unit :=
  (A.pl ℓ).T.tensorPower (q * (R₀ - j)) ((A.pl ℓ).val_fld_6074 ((q : ℝ≥0) • y)).pt.1

theorem witt_subspace_mem_lem_388 (q j : ℕ) : polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact tendsto_mem_lem_8 _ ((A.pl ℓ).val_fld_6074 _).pt.2
theorem witt_subspace_eq_lem_2380 (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 ℓ S) (polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j) - (A.pl ℓ).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j) =
      A.primePrimeDef_26 ℓ S ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)) + q * ((1 - ConvexMeasureNs826.matrixLinearDef_900 S) * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem)) := by
  have hN := ((A.pl ℓ).val_fld_6074 ((q : ℝ≥0) • y)).pt.2
  have h := fun t => convex_measure_eq_lem_7230 (A.prop_fld_224 ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).convex_measure_eq_lem_324 ((q : ℝ≥0) • y)
  simp only [neg_neg, Place.convex_measure_eq_lem_7024, FilteredRingGrading.integral_le_lem_12] at h h0
  rw [polynomial_rings_ne_zero_of_matrix_abs_lem, primePrimeDef_26, Place.convex_measure_eq_lem_2114, h, h, card_eq_lem_554 _ hN, h0, FilteredRingGrading.integral_le_lem_12, (A.prop_fld_224 ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem padic_val_matrix_le_lem (hy : A.ConvexMeasureReductionNs2 y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.IsPolynomialRingsExistsPred102 ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      polynomial_rings_ne_zero_of_matrix_abs_lem ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have core_arithmetic_eq_lem_15176 := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.prop_fld_224 ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).prop_fld_572 _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (FilteredRingGrading.convex_measure_eq_lem_7182 hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.prop_fld_2220] at h1
  rw [A.coeffAbsSumDef ℓ _ hB w hw0]
  refine (convex_measure_le_lem_3892 (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 core_arithmetic_eq_lem_15176; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [core_arithmetic_eq_lem_15122 _ _ hB, polynomial_rings_ne_zero_of_matrix_abs_lem]; exact (submodule_abs_le_lem_32 _ ((A.pl ℓ).T.submodule_lt_lem_10 _ _ hB) hN).2 h1
theorem witt_subspace_mem_lem_558 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.IsPolynomialRingsExistsPred102 ℓ (U j)).1 := by
  classical
  rw [witt_subspace_eq_lem_3514] at hx
  exact (core_arithmetic_iff_lem_32 (f := fun _ => j)).1 (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j))
theorem witt_subspace_eq_of_matrix_det_lem_2 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.IsPolynomialRingsExistsPred102 ℓ (coreArithmeticDef_22 (matrixMatrixDef_262 ℚ g) y R₀ e) = (A.IsPolynomialRingsExistsPred102 ℓ (mvpoly_poly_tot_deg_exists_lem y R₀ e)).map (ConvexMeasureNs2026.matrixDef_736 g e) := by
  have h : ConvexMeasureNs2026.matrixDef_736 (adjugate g) e * ConvexMeasureNs2026.matrixDef_736 g e = 1 := by
    rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, mul_adjugate, hg, one_smul, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]
  rw [coreArithmeticDef_22, show ConvexMeasureNs2026.matrixDef_736 (matrixMatrixDef_262 ℚ g) e = matrixMatrixDef_262 ℚ (ConvexMeasureNs2026.matrixDef_736 g e) from
    (ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174 (Int.castRingHom ℚ) g e).symm]
  exact witt_subspace_eq_of_matrix_lem_20 ℓ h _
variable (d : ConvexMeasureNs62 A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem padic_val_sum_le_of_matrix_det_lem (hΓ : A.ConvexMeasureNs104 Γ) (hy : A.ConvexMeasureReductionNs2 y) (hz : A.ConvexMeasureReductionNs2 z) (hR : ConvexMeasureNs2026.ConvexMeasureNs836 z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ coreArithmeticDef_22 (matrixMatrixDef_262 ℚ g) y R₀ e)
    (top : IsAbsExistsPred156 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * ConvexMeasureNs2026.matrixDef_736 g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, IsCoreArithmeticLePred112 z R₁ j * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) ≤
      A.matrixMatrixPrimeDef_2 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).abs_eq_zero_lem_218 ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.IsPolynomialRingsExistsPred102 ℓ (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁))).map (fromCols r 1) ≤
      (A.IsPolynomialRingsExistsPred102 ℓ (mvpoly_poly_tot_deg_exists_lem y R₀ e)).map (r * ConvexMeasureNs2026.matrixDef_736 g e) ⊔ A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.matrixDef_52 z R₁) := by
    rw [matrix_linear_prop_lem_1388, A.prop_fld_1888, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← witt_subspace_eq_of_matrix_det_lem_2 ℓ hg]
    exact sup_le_sup_right (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((A.IsPolynomialRingsExistsPred102 ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.sum_le_lem_1504 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j ⊔ A.IsPolynomialRingsExistsPred102 ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := submodule_matrix_iff_lem.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := polynomial_rings_iff_lem_6.1 ha
      exact submodule_matrix_iff_lem.2 ⟨_, polynomial_rings_mem_lem_578 j (witt_subspace_mem_lem_558 ℓ hc) fun i => padic_val_matrix_le_lem ℓ hy hu hℓ (dvd j i), _,
        witt_subspace_mem_lem_558 ℓ hb j, rfl⟩).trans_eq (by rw [← core_arithmetic_eq_lem_14748 ℓ, ← top])
  have hf := log_ne_zero_of_matrix_lem ℓ (d.summable (fromCols r 1) (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁))
    (convex_measure_eq_lem_7706 hΓ (matrix_linear_prop_lem_1896 fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    witt_subspace_le_lem_362 (A.prop_fld_224 ℓ _).1 (witt_subspace_mem_lem_388 ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [Place.integral_eq_lem_404 _ _ hz.1 _ h0, (convex_measure_iff_lem_166.2 hR).sum_integral_mem_lem_10 one_pos
    (fun S => (A.pl ℓ).T.convexMeasureDef_562 ((A.pl ℓ).IsPolynomialRingsExistsPred102 S) ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)).pt.1)
    (by rw [Place.matrix_eq_lem_1346, card_abs_eq_zero_lem_12 ((A.pl ℓ).nu_2 _).pt.2])
    (by rw [Place.core_arithmetic_eq_lem_14748, ← CoreArithmeticNs170.Sub.matrix_mem_lem_262 (A.pl ℓ).T.o, card_mem_lem_6 ((A.pl ℓ).nu_2 _).pt.2]
        simpa [Place.convex_measure_eq_lem_7024] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [sum_mem_lem_2178 R₁ fun a =>
      (A.pl ℓ).T.convexMeasureDef_562 ((A.pl ℓ).IsPolynomialRingsExistsPred102 (z.step a)) ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [witt_subspace_eq_lem_2380]
  simp only [IsCoreArithmeticLePred112, primePrimeDef_26, A.prop_fld_2220]
theorem matrix_log_le_of_det_lem (hΓ : A.ConvexMeasureNs104 Γ) (hy : A.ConvexMeasureReductionNs2 y) (hz : A.ConvexMeasureReductionNs2 z) (hR : ConvexMeasureNs2026.ConvexMeasureNs836 z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ coreArithmeticDef_22 (matrixMatrixDef_262 ℚ g) y R₀ e)
    (top : IsAbsExistsPred156 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * ConvexMeasureNs2026.matrixDef_736 g e) j i) :
    A.wittSubspaceDef_534 u z y + Real.log u * ∑ j, IsCoreArithmeticLePred112 z R₁ j * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) ≤ ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred u, Real.log ℓ *
      A.matrixMatrixPrimeDef_2 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) := by
  rw [sum_le_lem_1100 hu, ← padic_val_log_sum_mem_lem_8 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [padicValLogPrimeDef, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (padic_val_sum_le_of_matrix_det_lem ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((coprime_disjoint_iff_of_prime_lem hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end CoreArithmeticNs1568
end PlacedTensorLiouville
