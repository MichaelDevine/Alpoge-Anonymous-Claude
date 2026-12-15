import Proofs.WittSubspace.WittSubspaceNs334Matrix622Part2
import Proofs.ConvexMeasure.WittSubspaceNs334ConvexMeasureIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2226TensorLiouvilleLtPart2
import Proofs.WittSubspace.PlacedTensorLiouvilleLogSumLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs310
variable {A : ConvexMeasureReductionNs} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem witt_subspace_eq_lem_560 (C : A.CoreArithmeticNs2430 k R H N z) (u : ℕ) (v : Fin k) :
    WittSubspaceNs334.matrixDef_622 C.E v ((u : ℤ), 1) = u - N v := by
  simp [WittSubspaceNs334.matrixDef_622, C.submoduleZmodDef_2 v, CoreArithmeticNs1622.coreArithmeticDef_22, sub_eq_add_neg]

theorem abs_le_lem_2132 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : norm_integral_eq_of_measurable_lem y ≤ R :=
  (convex_measure_iff_lem_166.2 hy).computable_exists_lem_38.abs_le_lem_2132 R.cast_nonneg A.mass_2.le

theorem matrix_linear_le_lem_668 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R :=
  (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass_2 y).trans (abs_le_lem_2132 hy)

theorem abs_le_lem_1222 {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : |y.integrable_integral_eq_of_tendsto_lem| ≤ R :=
  (FilteredRingGrading.abs_le_lem_1098 (L := A.M.Sub Unit) A.mass_2 y).trans (abs_le_lem_2132 hy)

theorem log_le_of_prime_lem_28 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  have h := (A.mvpoly_poly_coeff_ne_zero_lem ℓ).abs_le_lem_1136 y ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((m : ℝ≥0) • x))
  rw [Place.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (norm_integral_eq_of_measurable_lem x.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by ring

theorem sum_le_lem_1400 {E : A.B.WittSubspaceNs624 k} {q : A.F × A.F} (hp : E.MatrixLinearNs2764 q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 q) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
      (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem) * ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v := by
  have PolynomialRingsNs1248 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  have val_fld_5684 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 q) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1
  have h_eq_hyp_8354 : (E.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem = ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := E.convex_measure_ne_zero_lem_170 hp ▸ E.sum_eq_lem_2154 hp.1
  have inner : t * (E.PolynomialRingsNs1248 - (E.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v := by
    rw [h_eq_hyp_8354, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (abs_le_lem_1222 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (abs_le_lem_1222 val_fld_5684)
  have ncard_abs_lt_of_card_lem := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 (show mass_2 (A.M.Sub Unit) = 1 from A.mass_2)]
  rw [PolynomialRingsNs1248] at ncard_abs_lt_of_card_lem range ⊢
  linarith

theorem log_prime_le_of_coprime_lem (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    WittSubspaceNs838.log_prime_le_of_coprime_lem hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨lin_indep_submodule_disjoint_exists_lem, mem, coreArithmeticDef_1400⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← WittSubspaceNs838.log_sum_mem_of_prime_lem_4 all, Finset.sum_union lin_indep_submodule_disjoint_exists_lem]
  linarith

theorem log_abs_le_lem_136 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (h_abs_le_hyp_90 : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 h_abs_le_hyp_90).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem log_abs_le_lem_80 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem finrank_lt_lem_86 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end WittSubspaceNs310

open WittSubspaceNs310 in
theorem witt_subspace_eq_lem_3276 (h_step_hyp_29500 : WittSubspaceNs334.WittSubspaceNs560) (h_step_hyp_7826 : WittSubspaceNs334.CoreArithmeticNs3648) : IsLogSumLePred4 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.CoreArithmeticNs16) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.CoreArithmeticNs16 => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have matrix_linear_exists_lem_288 : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.CoreArithmeticNs16) : A.F), 1) := by simp [p]
  have hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)) := matrix_linear_exists_lem_288 ▸ CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C hs
  have h_step_hyp_26934 : C.convex_measure_eq_lem_120 u = E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F)) := by rw [matrix_linear_exists_lem_288]; rfl
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by simp [E, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  have val_fld_5684 : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))) E.PolynomialRingsNs1248 := E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.convex_measure_eq_zero_lem_348 (C.convexMeasureDef_462 v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have h_sum_hyp_8 : 0 ≤ logDef_2 2000 k R H := by unfold logDef_2; positivity
  have h_le_hyp_7422 : logDef_2 2000 k R H ≤ (k + 1) * logDef_2 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) h_sum_hyp_8]
  have hny := matrix_linear_le_lem_668 val_fld_5684
  have h_eq_hyp_786 := convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).matrix_linear_eq_lem_3254
  rw [h_step_hyp_26934]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hR1
  · have hD := WittSubspaceNs334.integrable_mem_lem_2 A _ E.PolynomialRingsNs1248 (h_step_hyp_26934 ▸ CoreArithmeticNs2226.CoreArithmeticNs606.fin C hs) val_fld_5684
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).matrix_linear_eq_lem_3254 = 0 := le_antisymm hny h_eq_hyp_786
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.PolynomialRingsNs1248 = 0 := by simp [E, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← h_eq_hyp_1778]; exact_mod_cast hR1
  have hnz : ∀ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 ≤ R := fun v => (matrix_linear_le_lem_668 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := log_prime_le_of_coprime_lem (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have matrixDef_726 : ∀ v, WittSubspaceNs334.matrixDef_622 E v p = u - N v := witt_subspace_eq_lem_560 C u
  have main := h_step_hyp_29500 A E p 𝔓 isCoprime_one_right hp hd
  have sec := h_step_hyp_7826 A E (2 * E.PolynomialRingsNs1248) (by omega) hR1
  simp only [matrixDef_726] at main
  rw [finrank_lt_lem_86 hu] at main
  set y := E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := sum_le_lem_1400 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := log_abs_le_lem_80 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have artin_galois_prop_lem_1946 : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * ∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254) + L * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * ∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => log_le_of_prime_lem_28 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (convex_measure_eq_zero_lem_728 _) h_eq_hyp_786)
      exact (WittSubspaceNs838.log_sum_le_of_prime_lem_58 _ _).trans (log_abs_le_lem_136 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 := Finset.sum_nonneg fun v _ => convex_measure_eq_zero_lem_728 _
  have prod : L * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * ∑ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq h_eq_hyp_1778) hS hS0 (by positivity)) hL
  have h_log_hyp_382 : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.convex_measure_eq_lem_4866, h_eq_hyp_1778, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_log_hyp_232 : Real.log (2 * (E.PolynomialRingsNs1248 : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [h_eq_hyp_1778, mul_assoc]
  rw [h_log_hyp_232, h_eq_hyp_1778] at main
  rw [h_eq_hyp_1778] at mid sec h_log_hyp_382
  simp only [← hy] at mid
  have convexMeasureDef_462 : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.convexMeasureDef_462]
  have h_step_hyp_32986 : ∀ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 := fun v => by rw [C.convexMeasureDef_462]
  simp only [Finset.sum_neg_distrib, convexMeasureDef_462] at sec
  simp only [h_step_hyp_32986] at artin_galois_prop_lem_1946 prod hS0 ⊢
  have convexMeasureDef_696 : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have h_le_hyp_4254 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have h_eq_hyp_9524 := mul_le_mul_of_nonneg_right h_log_hyp_382 (sq_nonneg ((k : ℝ) * R))
  have h_step_hyp_48498 : logDef_2 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold logDef_2; ring
  have matrix_linear_eq_zero_lem_758 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
