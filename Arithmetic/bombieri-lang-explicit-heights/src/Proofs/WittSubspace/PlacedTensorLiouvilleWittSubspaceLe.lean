module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingCoeffLe176
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixEq2208

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs1568
open MatrixLinearNs110 CoreArithmeticNs170.Sub Matrix Closed2

theorem witt_subspace_le_lem_362 {T : Closed2} {S n : T.toCoreArithmeticNs170.Sub Unit} (hS : T.ConvexMeasureNs26 S) (hn : n ∈ T.L Unit) :
    T.convexMeasureDef_562 S n - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := ConvexMeasureNs998.core_arithmetic_le_lem_4830
  have lim := (tendsto_eq_lem_90 hS hn).sub (tendsto_eq_lem_90 hS ho)
  rw [convex_measure_eq_zero_lem_446 hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨prop_fld_1452, hnφ⟩ := convex_measure_mem_lem_230 hS hn φ
  obtain ⟨h_finrank_le_hyp_98, h_step_hyp_27852⟩ := convex_measure_mem_lem_230 hS ho φ
  have le : S ≤ T.tensorPower (-φ) S := (convex_measure_mem_lem_46 hS.1).ge.trans (convex_measure_le_lem_3892 (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.convex_measure_le_lem_2880 T.o (n ⊔ S) (T.tensorPower (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (ConvexMeasureNs998.core_arithmetic_ne_of_matrix_lem (T.prop_fld_1106 _ ho)
    ((convex_measure_iff_lem_172 ((T.C _).sup_mem (T.prop_fld_1106 _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.convex_measure_le_lem_3936 _ le_sup_left)))) h₁
  have h₃ := convex_measure_eq_lem_4834 h_finrank_le_hyp_98 prop_fld_1452
  have h₄ : 0 ≤ (T.rel (n ⊔ T.tensorPower (-φ) S) (T.o ⊔ T.tensorPower (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, h_step_hyp_27852, ConvexMeasureNs1682.convex_measure_eq_zero_lem_570]
  simp only [IsArtinGaloisLtPred2, CoreArithmeticNs170.Sub.matrix_mem_lem_262] at h₃ ⊢
  linarith

variable {A : MatrixLinearNs110} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def polynomial_rings_ne_zero_of_matrix_abs_lem (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toCoreArithmeticNs170.Sub Unit :=
  (A.pl ℓ).T.tensorPower (q * (R₀ - j)) ((A.pl ℓ).val_fld_6074 ((q : ℝ≥0) • y)).pt.1

theorem witt_subspace_mem_lem_388 (q j : ℕ) : polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := tendsto_mem_lem_8 _ ((A.pl ℓ).val_fld_6074 _).pt.2

theorem witt_subspace_eq_lem_2380 (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 ℓ S) (polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j) - (A.pl ℓ).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j) =
      A.primePrimeDef_26 ℓ S ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)) + q * ((1 - ConvexMeasureNs826.matrixLinearDef_900 S) * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem)) := by
  have hν := ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)).pt.2
  have e : polynomial_rings_ne_zero_of_matrix_abs_lem ℓ q y R₀ j = (A.pl ℓ).T.tensorPower (-(-(q * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem)))) ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)).pt.1 := by
    rw [Place.convex_measure_eq_lem_2114, ← core_arithmetic_eq_lem_15122 _ _ ((A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 _).pt.2), FilteredRingGrading.integral_le_lem_12, polynomial_rings_ne_zero_of_matrix_abs_lem]
    congr 1
    push_cast
    ring
  have convex_measure_eq_lem_7024 : (A.pl ℓ).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 ((A.pl ℓ).nu_2 ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).abs_eq_zero_lem_218 _ y).2.1
  rw [e, convex_measure_eq_lem_7230 (A.prop_fld_224 ℓ S).1 hν, card_eq_lem_554 _ hν, convex_measure_eq_lem_7024, (A.prop_fld_224 ℓ S).2, primePrimeDef_26, Fintype.card_unit]
  push_cast
  ring

theorem padic_val_matrix_le_lem (hy : A.ConvexMeasureReductionNs2 y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.IsPolynomialRingsExistsPred102 ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ polynomial_rings_ne_zero_of_matrix_abs_lem ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.prop_fld_224 ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).prop_fld_572 _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [FilteredRingGrading.convex_measure_eq_lem_7182 hq₀, NNReal.coe_natCast, ← A.prop_fld_2220] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (core_arithmetic_le_lem_4274 _ _ _).trans (le_trans ?_
    ((submodule_abs_le_lem_32 _ ((A.pl ℓ).T.submodule_lt_lem_10 _ _ hC) ((A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 _).pt.2)).2 h₃))
  rw [← core_arithmetic_eq_lem_15122 _ _ hC, A.coeffAbsSumDef ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact convex_measure_le_lem_3892 h₂ hC

theorem witt_subspace_mem_lem_558 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.IsPolynomialRingsExistsPred102 ℓ (U j)).1 := by
  rw [witt_subspace_eq_lem_3514] at hx
  exact core_arithmetic_iff_lem_32.1 (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j))

theorem witt_subspace_eq_of_matrix_det_lem_2 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.IsPolynomialRingsExistsPred102 ℓ (coreArithmeticDef_22 (matrixMatrixDef_262 ℚ g) y R₀ e) = (A.IsPolynomialRingsExistsPred102 ℓ (mvpoly_poly_tot_deg_exists_lem y R₀ e)).map (ConvexMeasureNs2026.matrixDef_736 g e) := by
  have split : ConvexMeasureNs2026.matrixDef_736 g.adjugate e * ConvexMeasureNs2026.matrixDef_736 g e = 1 := by
    rw [← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, mul_adjugate, hg, one_smul, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem]
  rw [← witt_subspace_eq_of_matrix_lem_20 ℓ split, coreArithmeticDef_22]
  exact congrArg (fun t => A.IsPolynomialRingsExistsPred102 ℓ (CoreArithmeticNs170.Sub.map t _)) (ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174 (Int.castRingHom ℚ) g e).symm

variable (d : ConvexMeasureNs62 A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem padic_val_sum_le_of_matrix_det_lem (hΓ : A.ConvexMeasureNs104 Γ) (hy : A.ConvexMeasureReductionNs2 y) (hz : A.ConvexMeasureReductionNs2 z) (hR : ConvexMeasureNs2026.ConvexMeasureNs836 z R₁) (hg : g.det = 1)
    (le : Γ ≤ coreArithmeticDef_22 (matrixMatrixDef_262 ℚ g) y R₀ e)
    (top : IsAbsExistsPred156 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * ConvexMeasureNs2026.matrixDef_736 g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, IsCoreArithmeticLePred112 z R₁ j * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) ≤
      A.matrixMatrixPrimeDef_2 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) := by
  have fin := log_ne_zero_of_matrix_lem ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (convex_measure_eq_lem_7706 hΓ (matrix_linear_prop_lem_1896 fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.IsPolynomialRingsExistsPred102 ℓ Γ).map r ≤ (A.IsPolynomialRingsExistsPred102 ℓ (mvpoly_poly_tot_deg_exists_lem y R₀ e)).map (r * ConvexMeasureNs2026.matrixDef_736 g e) := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← witt_subspace_eq_of_matrix_det_lem_2 ℓ hg]
    exact matrix_le_lem_6 r ((A.IsPolynomialRingsExistsPred102 ℓ).mono le)
  have coords := (A.pl ℓ).T.sum_le_lem_1504 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => polynomial_rings_ne_zero_of_matrix_abs_lem ℓ (padicValInt ℓ u) y R₀ j ⊔ A.IsPolynomialRingsExistsPred102 ℓ (z.step (R₁ - j)))
    (X := (A.IsPolynomialRingsExistsPred102 ℓ Γ).map r ⊔ A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.matrixDef_52 z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := submodule_matrix_iff_lem.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact submodule_matrix_iff_lem.2 ⟨_, polynomial_rings_mem_lem_578 j (witt_subspace_mem_lem_558 ℓ hc) fun i => padic_val_matrix_le_lem ℓ hy hu hℓ (dvd j i), _,
        witt_subspace_mem_lem_558 ℓ hs j, rfl⟩
  have tau : A.matrixMatrixPrimeDef ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.IsPolynomialRingsExistsPred102 ℓ Γ).map r ⊔ A.IsPolynomialRingsExistsPred102 ℓ (ConvexMeasureNs2026.matrixDef_52 z R₁)) := by
    rw [matrixMatrixPrimeDef, show CoreArithmeticNs170.Sub.map _ _ = _ from top, core_arithmetic_eq_lem_14748, A.prop_fld_1888, matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem]
  rw [← tau] at coords
  rw [sum_mem_of_prime_lem_12 ℓ hR _ ((A.pl ℓ).abs_eq_zero_lem_218 _ y).2.1, sum_mem_lem_2178 R₁ fun a => A.primePrimeDef_26 ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (witt_subspace_eq_lem_2380 ℓ _ j _).ge.trans
    (witt_subspace_le_lem_362 (A.prop_fld_224 ℓ _).1 (witt_subspace_mem_lem_388 ℓ _ _))

theorem matrix_log_le_of_det_lem (hΓ : A.ConvexMeasureNs104 Γ) (hy : A.ConvexMeasureReductionNs2 y) (hz : A.ConvexMeasureReductionNs2 z) (hR : ConvexMeasureNs2026.ConvexMeasureNs836 z R₁) (hg : g.det = 1)
    (le : Γ ≤ coreArithmeticDef_22 (matrixMatrixDef_262 ℚ g) y R₀ e)
    (top : IsAbsExistsPred156 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * ConvexMeasureNs2026.matrixDef_736 g e) j i) :
    A.wittSubspaceDef_534 u z y + Real.log u * ∑ j, IsCoreArithmeticLePred112 z R₁ j * (R₀ - j - y.integrable_integral_eq_of_tendsto_lem) ≤ ∑ ℓ ∈ IsDisjointAbsPrimeEventuallyPred u, Real.log ℓ *
      A.matrixMatrixPrimeDef_2 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (matrix_linear_prop_lem_1388 Γ (ConvexMeasureNs2026.matrixDef_52 z R₁)) := by
  rw [sum_le_lem_1100 hu, ← padic_val_log_sum_mem_lem_8 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [padicValLogPrimeDef, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (padic_val_sum_le_of_matrix_det_lem ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((coprime_disjoint_iff_of_prime_lem hu).1 hℓ))) (Real.log_natCast_nonneg _)

end CoreArithmeticNs1568
end PlacedTensorLiouville
