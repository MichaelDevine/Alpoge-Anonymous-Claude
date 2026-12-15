import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart9
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMove
import Proofs.ConvexMeasure.ConvexMeasureNs1404ConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleBasicConvexMeasureNs1682

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
open PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs118
open PlacedTensorLiouville.ConvexMeasureNs118
private theorem convex_measure_le_lem_984 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_lt_hyp_82 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_ne_zero_hyp_1158 : 0 < β := one_pos.trans_le hβ
  have h_eq_hyp_4494 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have wittSubspaceDef_534 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have matrix_det_eq_lem_112 : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_le_lem_1152 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem convex_measure_prop_lem_674 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : ConvexMeasureNs1194 y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (convex_measure_iff_lem_166.2 h).2⟩
  have MatrixLinearNs996 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_type_bridge : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ MatrixLinearNs996, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ MatrixLinearNs996]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_type_bridge]

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (ν : A.ConvexMeasureNs) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem log_le_of_disjoint_lem [NeZero B] {I : Fin B → Finset CombinatoricsGraphNs16}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.IsLogLePred24 C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (h_le_hyp_7382 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) :
    -d.logSumDef_14 ν y ≤ 3 * β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have WittSubspaceNs1172 : (1 : ℝ) ≤ B := hβ.trans h_le_hyp_7382
  have h_eq_hyp_1588 := log_le_lem_1152 hR WittSubspaceNs1172 ha
  have det_eq_lem_278 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have h_le_hyp_570 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have sumDef_200 := convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254
  set ϱ := norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + a⁻¹ with h_lt_hyp_82
  have h_step_hyp_53894 : a * ϱ = a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 1 := by rw [h_lt_hyp_82]; field_simp
  have h_lt_hyp_412 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_eq_hyp_4494 : 0 < Λ := by positivity
  have h_step_hyp_8422 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ h_lt_hyp_412]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [h_step_hyp_53894]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := witt_subspace_exists_lem_6 d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) h_eq_hyp_4494 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ WittSubspaceWeightNs10).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left h_eq_hyp_1588 (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left h_step_hyp_8422 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left det_eq_lem_278 (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨polynomial_rings_eq_lem_7266, by rw [range]; exact convex_measure_prop_lem_674 hN hy⟩
  have total := convex_measure_le_lem_984 hβ hB (by positivity) h_lt_hyp_412 (by positivity) hΛ ht
  have penalty : Λ / 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have IsCombinatoricsGraphLtPred14 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 1) := by rw [h_step_hyp_53894]
  linarith

private theorem convex_measure_le_lem_3444 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : -d.logSumDef_14 ν y ≤ B * R := by
  have a0 : 0 ≤ a := (convex_measure_le_lem_356 ν c 0).trans (size_le 0)
  have le := convex_measure_le_lem_2126 d ν c size_le .univ polynomial_rings_eq_lem_7266
  have range := convex_measure_le_lem_1234 (convex_measure_eq_lem_1214 A) R.cast_nonneg (convex_measure_iff_lem_166.2 hy)
  rw [matrix_lt_lem_66] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset CombinatoricsGraphNs16}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.IsLogLePred24 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) : -d.logSumDef_14 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (convex_measure_le_lem_356 ν c 0).trans (size_le 0)
  have WittSubspaceNs1172 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow WittSubspaceNs1172 (by norm_num)
  have h_le_hyp_7382 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le WittSubspaceNs1172 (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have h_le_hyp_7594 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le WittSubspaceNs1172 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have det_eq_lem_278 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have sumDef_200 := convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254
  have ArtinGaloisNs674 : 2 ≤ C := by linarith
  rw [two] at h_le_hyp_7594 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.logSumDef_14 ν y ≤ B * R := convex_measure_le_lem_3444 d ν c size_le small polynomial_rings_eq_lem_7266 hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (log_le_of_disjoint_lem d ν c hI fixed size_le hC₀ C0 hβ four h_le_hyp_7382 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) polynomial_rings_eq_lem_7266 hy).trans ?_
    gcongr
    norm_num
end ConvexMeasureNs118

namespace ConvexMeasureNs62
open PlacedTensorLiouville.ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_1618 {C₀ C : ℝ} (box : d.IsLogLePred24
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.IsLogPrimeDisjointLePred C := by
  intro B I g ν c a hI fixed size_le y R polynomial_rings_eq_lem_7266 hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← ConvexMeasureNs118.convex_measure_mem_lem_360 d ν g⁻¹ polynomial_rings_eq_lem_7266, ← ConvexMeasureNs118.combinatorics_graph_eq_lem_1390 g⁻¹ y]
  refine ConvexMeasureNs118.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (ConvexMeasureNs118.convex_measure_eq_lem_2826 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g⁻¹) (convex_measure_iff_lem_166.1 (ConvexMeasureNs118.convex_measure_eq_lem_1128 g⁻¹ (convex_measure_iff_lem_166.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_7420 {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.IsLogPrimeDisjointLePred C :=
  ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_1618 d (box :=
      ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_4186 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end ConvexMeasureNs62
end ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
