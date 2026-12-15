module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.MatrixLinear.AbelianHeightsNs14MatrixCoeffLt
public import Proofs.CombinatoricsGraph.PolyCoeffLt60
public import Proofs.WittSubspace.CoreArithmeticNs1216MatrixEq1088Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexLe4Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.Loc.MatrixLinearNs544

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial
open scoped ENNReal

variable {A : MatrixLinearNs110}

theorem padic_val_eq_of_prime_lem_4 (ℓ : Nat.Primes) (c : ℤ) (n : ℕ) :
    padicValInt ℓ (c ^ n) = n * padicValInt ℓ c := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  simp only [padicValInt, Int.natAbs_pow]
  exact padicValNat.pow _ n

open CoreArithmeticNs170 CoreArithmeticNs170.Sub AbelianHeightsNs14 Poly in
theorem core_arithmetic_le_of_nat_deg_lem_2 (ℓ : Nat.Primes) {b : ℕ} {L : (A.pl ℓ).T.Sub (Fin b)}
    (hX : L.map (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b) ≤ L) (p : ℤ[X]) : L.map (matrixCoeffDef_6 p b b) ≤ L := by
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hX' := Sub.matrix_iff_lem_18.1 hX
  rw [Sub.matrix_iff_lem_18]
  have hC : ∀ c : ℤ, L ≤ L.tensorLiouvilleDef_10 (matrixCoeffDef_6 (C c) b b) := fun c => Sub.matrix_iff_lem_18.1 (by
    rw [matrix_det_coeff_eq_lem_8]
    exact (Sub.core_arithmetic_le_lem_4274 c 1 L).trans (Sub.matrix_eq_lem L).le)
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    have e : matrixCoeffDef_6 (p + q) b b = matrixCoeffDef_6 p b b + matrixCoeffDef_6 q b b := by
      ext r i
      simp [matrixCoeffDef_6, add_mul]
    rw [e, Sub.convex_measure_iff_lem]
    intro x hx
    rw [Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_zero_lem_80]
    exact add_mem (Sub.matrix_linear_iff_of_matrix_lem.1 (Sub.convex_measure_iff_lem.1 hp hx)) (Sub.matrix_linear_iff_of_matrix_lem.1 (Sub.convex_measure_iff_lem.1 hq hx))
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, matrix_coeff_lt_lem, Sub.convex_measure_iff_lem]
    intro x hx
    rw [Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_24950]
    exact Sub.matrix_linear_iff_of_matrix_lem.1 (Sub.convex_measure_iff_lem.1 h (Sub.matrix_linear_iff_of_matrix_lem.1 (Sub.convex_measure_iff_lem.1 hX' hx)))

open CoreArithmeticNs170 CoreArithmeticNs170.Sub AbelianHeightsNs14 in
theorem witt_subspace_eq_of_poly_prime_lem (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (matrix_eq_zero_lem_168 : (J.map (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {p : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (q : ℤ[X]) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 (p * q) b b)) =
      (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 p b b)) +
        (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 q b b)) := by
  have hX : (A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b) ≤ A.IsPolynomialRingsExistsPred102 ℓ J :=
    (A.convex_measure_eq_of_matrix_lem_88 ℓ _ J).trans ((A.IsPolynomialRingsExistsPred102 ℓ).mono matrix_eq_zero_lem_168)
  have h_ne_zero_hyp_538 : A.IsPolynomialRingsExistsPred102 ℓ J ∈ (A.pl ℓ).T.C (Fin b) := (A.prop_fld_224 ℓ J).1.1
  have hinj : Function.Injective (matrixCoeffDef_6 p b b).mulVec :=
    PlacedTensorLiouville.CoreArithmeticNs1216.matrix_det_inj_ne_zero_lem_2 (by rw [matrix_det_card_lt_lem]; exact pow_ne_zero _ hp)
  rw [matrix_coeff_lt_lem, ← Sub.matrix_eq_lem_46,
    (A.pl ℓ).T.rel_add (Sub.matrix_le_lem_6 _ (core_arithmetic_le_of_nat_deg_lem_2 ℓ hX q)) (core_arithmetic_le_of_nat_deg_lem_2 ℓ hX p),
    PlacedTensorLiouville.CoreArithmeticNs1216.witt_subspace_eq_of_matrix_inj_lem_8 A ℓ hinj h_ne_zero_hyp_538 ((A.pl ℓ).T.matrix_mem_fld_2 _ _ h_ne_zero_hyp_538)]

open AbelianHeightsNs14 in
theorem padic_val_eq_of_prime_lem_24 (ℓ : Nat.Primes) {b : ℕ} (J : A.M.Sub (Fin b)) {c : ℤ} (hc : c ≠ 0) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 (C c) b b)) =
      ENNReal.ofReal (padicValInt ℓ c * ConvexMeasureNs826.matrixLinearDef_900 J) := by
  obtain ⟨hpure, hrk⟩ := A.prop_fld_224 ℓ J
  rw [matrix_det_coeff_eq_lem_8, A.coeffAbsSumDef ℓ _ hpure.1 c hc, hpure.convex_measure_eq_lem_4098 (Nat.cast_nonneg _), hrk]

theorem padic_val_coeff_eq_of_poly_prime_lem (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (matrix_eq_zero_lem_168 : (J.map (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * ConvexMeasureNs826.matrixLinearDef_900 J) := by
  set τ : ℤ[X] → ℝ≥0∞ := fun p => (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ J) ((A.IsPolynomialRingsExistsPred102 ℓ J).map (matrixCoeffDef_6 p b b))
    with h_step_hyp_34342
  set v : ℕ := padicValInt ℓ (f.coeff 0) with h_step_hyp_56988
  set a : ℝ≥0∞ := ENNReal.ofReal (v * ConvexMeasureNs826.matrixLinearDef_900 J) with h_step_hyp_7092
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_le_hyp_2696 : ∀ (c : ℤ) (n : ℕ), c ≠ 0 → padicValInt ℓ c = n * v → τ (C c) = n * a := by
    intro c n hc h_exp_le_hyp_16
    simp only [h_step_hyp_34342]
    rw [padic_val_eq_of_prime_lem_24 ℓ J hc, h_exp_le_hyp_16, h_step_hyp_7092, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have h_integral_hyp_50 : ∀ p q : ℤ[X], (∀ i < b, p.coeff i = q.coeff i) → τ p = τ q := by
    intro p q h
    simp only [h_step_hyp_34342, AbelianHeightsNs14.matrix_linear_eq_of_coeff_lem_2 h]
  have hmul : ∀ p q : ℤ[X], p.coeff 0 ≠ 0 → τ (p * q) = τ p + τ q := fun p q hp =>
    witt_subspace_eq_of_poly_prime_lem ℓ matrix_eq_zero_lem_168 hp q
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (p : ℤ[X]) (n : ℕ), p.coeff 0 ≠ 0 → padicValInt ℓ (p.coeff 0) = n * v →
      τ p ≤ (b * n : ℕ) * a := by
    intro p n hp h_step_hyp_45388
    obtain ⟨r, hr⟩ := Poly.coeff_eq_zero_lem_212 p b
    have h1 : τ (p * r) = τ (C (p.coeff 0 ^ b)) := h_integral_hyp_50 _ _ fun i hi => by
      rw [hr i hi, coeff_C]
    rw [hmul p r hp, h_le_hyp_2696 _ (b * n) (pow_ne_zero _ hp) (by rw [padic_val_eq_of_prime_lem_4 ℓ _, h_step_hyp_45388]; push_cast; ring)]
      at h1
    rw [← h1]
    exact le_self_add
  have core_arithmetic_eq_zero_lem_46 : ∀ k : ℕ, (f ^ k).coeff 0 ≠ 0 := fun k => by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hf
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, τ (f ^ k) = k * τ f := by
    intro k
    induction k with
    | zero =>
      have h0 : τ (f ^ 0) = τ (C 1) := h_integral_hyp_50 _ _ fun i _ => by simp
      rw [h0, h_le_hyp_2696 1 0 one_ne_zero (by simp)]
      simp
    | succ k ih =>
      rw [pow_succ, hmul _ _ (core_arithmetic_eq_zero_lem_46 k), ih]
      push_cast
      ring
  have hbounds : ∀ k : ℕ, b ≤ k → 1 ≤ k →
      ((k + 1 - b : ℕ) : ℝ≥0∞) * a ≤ k * τ f ∧ (k : ℝ≥0∞) * τ f ≤ ((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a := by
    intro k h_le_hyp_774 _
    obtain ⟨q, polynomial_rings_eq_lem_1442, hq⟩ := Poly.coeff_lt_lem_68 f h_le_hyp_774
    have hc : f.coeff 0 ^ (k + 1 - b) ≠ 0 := pow_ne_zero _ hf
    have h_step_hyp_23164 : q.coeff 0 ≠ 0 := by rw [polynomial_rings_eq_lem_1442]; exact pow_ne_zero _ hf
    have h1 : τ (f ^ k) = τ (C (f.coeff 0 ^ (k + 1 - b)) * q) := h_integral_hyp_50 _ _ hq
    rw [deriv_coeff_nat_deg_le_lem_6, hmul _ _ (by rw [coeff_C_zero]; exact hc),
      h_le_hyp_2696 _ (k + 1 - b) hc (by rw [padic_val_eq_of_prime_lem_4 ℓ _])] at h1
    have h2 := mvpoly_poly_ideal_exists_lem_42 q (b - 1) h_step_hyp_23164 (by rw [polynomial_rings_eq_lem_1442, padic_val_eq_of_prime_lem_4 ℓ _])
    rw [h1]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl h2
  set K : ℕ := b + 1
  have hfin : τ f ≠ ⊤ := by
    obtain ⟨-, h⟩ := hbounds K (by omega) (by omega)
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at h
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) (top_le_iff.1 h)
  change τ f = a
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ha]
  congr 1
  set t := (τ f).toReal
  set α := a.toReal
  have h_eq_hyp_6764 : ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1 - b) * α ≤ k * t ∧ k * t ≤ ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
    intro k hk
    obtain ⟨h1, h2⟩ := hbounds k (by omega) (by omega)
    have e1 : (((k + 1 - b : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : (((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hb]
        push_cast
        ring
    have matrix_linear_eq_lem_9940 : ((k : ℝ≥0∞) * τ f).toReal = k * t := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    constructor
    · rw [← e1, ← matrix_linear_eq_lem_9940]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h1
    · rw [← e2, ← matrix_linear_eq_lem_9940]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) h2
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  set CoreArithmeticNs966 : ℝ := (b : ℝ) * (b - 1) * α + (b + 1) * α + 1
  have h_lt_hyp_366 : 0 < CoreArithmeticNs966 := by
    have : 0 ≤ (b : ℝ) * (b - 1) * α + (b + 1) * α := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        norm_num [hα0]
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
    linarith
  have h_eq_hyp_3334 : ∀ k : ℕ, K ≤ k → k * |t - α| ≤ CoreArithmeticNs966 := by
    intro k hk
    obtain ⟨h1, h2⟩ := h_eq_hyp_6764 k hk
    rcases le_total α t with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  by_contra coeff_ne_zero_of_val_lem
  have hpos : 0 < |t - α| := abs_pos.2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  obtain ⟨k, hk⟩ := exists_nat_gt (CoreArithmeticNs966 / |t - α| + K)
  have schemes_curves_mem_lem_272 : K ≤ k := by
    have : (K : ℝ) < k := by
      have : 0 ≤ CoreArithmeticNs966 / |t - α| := div_nonneg h_lt_hyp_366.le hpos.le
      linarith
    exact_mod_cast this.le
  have h := h_eq_hyp_3334 k schemes_curves_mem_lem_272
  have : CoreArithmeticNs966 < k * |t - α| := by
    have h3 : CoreArithmeticNs966 / |t - α| < k := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs1810.Loc.MatrixLinearNs544
