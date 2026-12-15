import Proofs.WittSubspace.WittSubspaceNs334Matrix622Part2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs560
variable {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem witt_subspace_eq_lem_1248 (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem witt_subspace_eq_lem_3204 {q : A.F × A.F} (hq : E.MatrixLinearNs2764 q) : A.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 q) := by
  rw [← E.convex_measure_ne_zero_lem_170 hq]
  refine ⟨(E.matrix_linear_eq_lem_9752.image (·.convex_measure_eq_lem_120 q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_4358, E.matrix_linear_eq_lem_7538 _ hq.1]
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) _ _).1

theorem convex_measure_eq_lem_882 {q : A.F × A.F} (hq : E.MatrixLinearNs2764 q) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 q) E.PolynomialRingsNs1248 :=
  E.convex_measure_ne_zero_lem_170 hq ▸ E.convex_measure_eq_lem_882 hq.1

theorem prime_eq_zero_lem_42 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.primePrimeDef_26 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at top
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, top]
  exact mul_eq_zero_of_right _ hn

theorem sum_mem_of_prime_lem_12 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) {n : A.X ℓ}
    (hn : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.primePrimeDef_26 ℓ (y.step i) n := by
  have hy' := convex_measure_iff_lem_166.2 hy
  have integral : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y n = ∫ c, A.B.primePrimeDef_26 ℓ (y.step c) n := by
    simp only [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).integral_eq_lem_404 y (hy'.convex_measure_eq_lem_52 one_pos) n hn, CoreArithmeticNs2482.primePrimeDef_26,
        A.B.prop_fld_2220]
  rw [integral, hy'.sum_integral_mem_lem_10 one_pos (fun S => A.B.primePrimeDef_26 ℓ S n) (prime_eq_zero_lem_42 ℓ n) (witt_subspace_eq_zero_of_prime_lem ℓ hn)
      (mul_one _).ge]
  simp

theorem sum_mem_lem_2088 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_)
      (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_mem_lem_1156 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    ∑ j ∈ Finset.range (2 * R), ConvexMeasureNs826.matrixLinearDef_900 (y.step (R - j)) = R + y.integrable_integral_eq_of_tendsto_lem := by
  rw [← hy.integral_eq_lem_234, A.mass_2, mul_one, add_comm]

theorem sum_mem_lem_1626 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mem_lem_1194 {q : A.F × A.F} (hq : E.MatrixLinearNs2764 q) :
    ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 q).step (E.PolynomialRingsNs1248 - j))) =
      norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 q) ^ 2 - E.PolynomialRingsNs1248 ^ 2 := by
  simp only [E.sum_mem_lem_2044 hq.1, E.convex_measure_ne_zero_lem_170 hq]
  rw [(convex_measure_eq_lem_882 E hq).finrank_abs_zmod_eq_lem, A.mass_2, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib,
      sum_mem_lem_1626,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem log_abs_le_lem_158 (R : ℕ) : (2 * R : ℕ) * (5 * coreArithmeticDef_2634 (4 * R + 1)) ≤
    200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : coreArithmeticDef_2634 (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [coreArithmeticDef_2634, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end WittSubspaceNs560

open WittSubspaceNs560 in
theorem witt_subspace_eq_lem_826 (h_step_hyp_55878 : WittSubspaceNs1104) (h_step_hyp_54660 : IsCoprimeLePred4) (h_step_hyp_6654 : ConvexMeasureNs1842) :
    WittSubspaceNs560 := by
  intro A k E p 𝔓 hc hp hd
  have int := convex_measure_eq_lem_882 E hp
  have fin := witt_subspace_eq_lem_3204 E hp
  have h_eq_hyp_2566 := sum_mem_lem_1194 E hp
  have artinGaloisDef_1432 := A.dg.nonpos _ (witt_subspace_eq_lem_1248 E 0)
  set y := E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (matrixDef_622 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.primePrimeDef_26 ℓ (y.step ((E.PolynomialRingsNs1248 : ℝ) - j))
    ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (matrixDef_622 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ((A.dg.deg (E.polynomialRingsDef_1168 (j + 1)) - A.dg.deg (E.polynomialRingsDef_1168 j)) +
      ht p * (ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) - j * ConvexMeasureNs826.matrixLinearDef_900 (y.step ((E.PolynomialRingsNs1248 : ℝ) - j))) + ConvexMeasureNs826.matrixLinearDef_900
          (y.step ((E.PolynomialRingsNs1248 : ℝ) - j)) * L -
      5 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248 + 1)) ≤ ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
          (b j + A.deg_ne_lem (y.step ((E.PolynomialRingsNs1248 : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [h_step_hyp_55878 A E p 𝔓 j hc hp hd, h_step_hyp_54660 A E p j hc hp hj,
        mono_abs_le_lem_30 (show 2 * j + 1 ≤ 4 * E.PolynomialRingsNs1248 + 1 by omega)]
  have artin_galois_prop_lem_1946 : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y
      ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (matrixDef_622 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ =>
        Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [sum_mem_of_prime_lem_12 ℓ int ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).abs_eq_zero_lem_218 _ 0).2.1, ← Finset.mul_sum,
      sum_mem_lem_2088 _ fun a => A.B.primePrimeDef_26 ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.deg_ne_lem (y.step ((E.PolynomialRingsNs1248 : ℝ) - j)) = -A.D y := by
    rw [h_step_hyp_6654 A y E.PolynomialRingsNs1248 fin int, neg_neg, sum_mem_lem_2088 _ fun a => A.deg_ne_lem (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * coreArithmeticDef_2634 _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.polynomialRingsDef_1168 j), h_eq_hyp_2566, sum_mem_lem_1156 int, artin_galois_prop_lem_1946, height,
      Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [log_abs_le_lem_158 E.PolynomialRingsNs1248]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
