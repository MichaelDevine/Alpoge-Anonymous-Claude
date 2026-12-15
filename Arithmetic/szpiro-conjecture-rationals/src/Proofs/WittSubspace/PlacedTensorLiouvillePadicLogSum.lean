module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
import Proofs.WittSubspace.PlacedTensorLiouvilleSubmoduleLeWitt
import Proofs.WittSubspace.PlacedTensorLiouvilleLogSumLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
open MatrixLinearNs110
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (C : ℝ)

def _root_.PlacedTensorLiouville.padicValLogSumDef_2 (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def IsPrimeCoprimeDisjointEqPred : Prop :=
  ∀ {k} (E : WittSubspaceNs624 A k) (p : ℤ × ℤ) (ν : ConvexMeasureNs A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.MatrixLinearNs2764 (primeDef p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + ht p * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
        (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) * ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValLogSumDef_2 (𝔓 v) (E.u v p) -
        C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) - d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (primeDef p))) ∧
    ∀ v₀, E.submoduleZmodDef_2 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + ht p * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
        (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) * (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValLogSumDef_2 (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).integrable_integral_eq_of_tendsto_lem) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) +
        d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v₀) E.PolynomialRingsNs1248 (E.R v₀) (p.2 / p.1) - d.logSumDef_14 ν (E.convex_measure_eq_lem_120 (primeDef p))

private theorem log_le_lem_1504 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem witt_subspace_eventually_lem_26 : ∀ᶠ C in atTop, d.IsPrimeCoprimeDisjointEqPred C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have matrix_linear_le_lem_536 := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.PolynomialRingsNs1248 : ℝ)) (log_le_lem_1504 E.PolynomialRingsNs1248))
  refine ⟨?_, fun v core_arithmetic_eq_lem_15176 h => ?_⟩
  · have sum := WittSubspaceNs838.log_card_sum_le_lem_2 d E ν hc hp hd hν (fun _ => 0) fun _ => WittSubspaceNs838.witt_subspace_le_of_coprime_lem_2 d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicValLogSumDef_2]
    linarith
  · have sum := WittSubspaceNs838.log_card_sum_le_lem_2 d E ν hc hp hd hν _ fun _ => WittSubspaceNs838.log_abs_le_lem_182 d E hp core_arithmetic_eq_lem_15176 h
    rw [WittSubspaceNs838.log_abs_sum_mem_lem_8 d (WittSubspaceNs838.convex_measure_eq_lem_882 E hp)] at sum
    simp only [padicValLogSumDef_2]
    linarith

section CombinatoricsGraphNs822
variable {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

private theorem abs_le_lem_1558 (v : Fin k) (i j : Fin 2) : |E.submoduleZmodDef_2 v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem convex_measure_eq_zero_lem_708 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((abs_le_lem_1558 E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem convex_measure_eq_zero_lem_554 : E.PolynomialRingsNs1248 = 0 ∨ (1 : ℝ) ≤ E.PolynomialRingsNs1248 ∧ (1 : ℝ) ≤ E.H := by
  refine E.PolynomialRingsNs1248.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast convex_measure_eq_zero_lem_708 E v⟩

private theorem abs_le_lem_716 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem log_abs_le_of_coprime_lem (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast WittSubspaceNs838.matrix_linear_eq_zero_of_coprime_lem_2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast convex_measure_eq_zero_lem_708 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    abs_le_lem_716 (abs_le_lem_1558 E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (abs_le_lem_1558 E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem log_abs_ne_zero_of_coprime_lem (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 w 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 w 0 0 ≠ 0 := fun e => E.IsMatrixLePred24 h <| by
    simp only [E.cast, matrixMatrixDef_262, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.submoduleZmodDef_2 v 0 0 * E.submoduleZmodDef_2 w 0 1 - E.submoduleZmodDef_2 v 0 1 * E.submoduleZmodDef_2 w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := abs_le_lem_716 (abs_le_lem_1558 E v 0 0) (abs_le_lem_1558 E w 0 1) (abs_le_lem_1558 E v 0 1)
      ((abs_neg _).trans_le (abs_le_lem_1558 E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => WittSubspaceNs838.witt_subspace_dvd_of_coprime_lem hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem log_prime_le_of_coprime_lem (hc : IsCoprime p.1 p.2) (hp : E.MatrixLinearNs2764 (primeDef p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicValLogSumDef_2 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) y z ≤
        A.wittSubspaceDef_534 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := WittSubspaceNs838.log_prime_le_of_coprime_lem (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp)
    (mul_nonneg zero_le_two (log_le_lem_1504 E.H)) (log_abs_ne_zero_of_coprime_lem E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨lin_indep_submodule_disjoint_exists_lem, mem, coreArithmeticDef_1400⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← WittSubspaceNs838.log_sum_mem_of_prime_lem_4 all, Finset.sum_union lin_indep_submodule_disjoint_exists_lem, padicValLogSumDef_2]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (WittSubspaceNs838.padic_val_log_abs_le_lem ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [sum_mem_of_prime_lem_6 (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v) y z _ all, Finset.sum_union lin_indep_submodule_disjoint_exists_lem]
    linarith [mul_le_mul_of_nonneg_right coreArithmeticDef_1400 (mul_nonneg (convex_measure_eq_zero_lem_728 z.matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254))]

variable {d C} in
private theorem ConvexMeasureNs630.log_sum_le_lem_84 (h : d.ConvexMeasureNs630 C) (ν : ConvexMeasureNs A) :
    -∑ v, d.logSumDef_14 ν (E.z v) - 4 * C * (E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H) + E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248)) ≤
      d.logSumDef_18 ν (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases convex_measure_eq_zero_lem_554 E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem sum_le_lem_1400 (hp : E.MatrixLinearNs2764 (primeDef p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
      (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) * ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v := by
  have PolynomialRingsNs1248 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  have inner : t * (E.PolynomialRingsNs1248 - (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v := by
    rw [WittSubspaceNs838.sum_eq_lem_2154 E hp, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (WittSubspaceNs838.abs_le_lem_1222 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (WittSubspaceNs838.abs_le_lem_1222 (WittSubspaceNs838.convex_measure_eq_lem_882 E hp))
  have ncard_abs_lt_of_card_lem := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 (show mass_2 (A.M.Sub Unit) = 1 from A.mass)]
  rw [PolynomialRingsNs1248] at ncard_abs_lt_of_card_lem range ⊢
  linarith
end CombinatoricsGraphNs822

theorem witt_subspace_eventually_lem_4 : ∀ᶠ C in atTop, d.IsLogCoprimeSumLePred C := by
  obtain ⟨C₁, artinGaloisDef_1432, h₁⟩ := (d.log_prime_sum_eventually_lem.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.witt_subspace_eventually_lem_26.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := artinGaloisDef_1432.log_sum_le_lem_84 E (ConvexMeasureNs.triv A)
  have main := (star E p (ConvexMeasureNs.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p))))
  simp only [padicValLogSumDef_2, Finset.sum_empty, mul_zero, Finset.sum_const_zero, convex_measure_eq_zero_lem_158] at low main
  rw [← ht] at height
  rcases convex_measure_eq_zero_lem_554 E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have h_log_hyp_202 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := Real.log_le_log (by positivity) (by nlinarith)
  have h_log_hyp_232 : Real.log (2 * E.PolynomialRingsNs1248) ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.PolynomialRingsNs1248 : ℝ)
  linarith [mul_le_mul_of_nonneg_left h_log_hyp_202 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left h_log_hyp_232 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left h_log_hyp_232 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((log_le_lem_1504 E.PolynomialRingsNs1248).trans h_log_hyp_232))]

private theorem log_le_lem_590 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ logDef_2 C k R H := by
  have convexMeasureDef_696 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (log_le_lem_1504 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (log_le_lem_1504 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [logDef_2, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right convexMeasureDef_696 (mul_nonneg h₁ X)]

theorem witt_subspace_eventually_lem_14 : ∀ᶠ C in atTop, d.IsLogCoprimeAbsLePred C := by
  obtain ⟨C₁, artinGaloisDef_1432, h₁⟩ := (d.log_prime_sum_eventually_lem.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.witt_subspace_eventually_lem_26.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have PolynomialRingsNs1248 : E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, hR]
  obtain ⟨𝔓, hd, share⟩ := log_prime_le_of_coprime_lem E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ h_le_hyp_8414 => hν ℓ h_le_hyp_8414 v ((share v).1 ℓ hℓ)
  have low := artinGaloisDef_1432.log_sum_le_lem_84 E ν
  have err := PolynomialRingsNs1248 ▸ log_le_lem_590 h₁ h₂ hC k R E.H
  have h_log_hyp_202 := log_le_lem_1504 E.H
  have core_arithmetic_eq_lem_8050 : ∀ v, norm_integral_eq_of_measurable_lem (E.z v).matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (WittSubspaceNs838.matrix_linear_le_lem_668 (E.int v)) (WittSubspaceNs838.matrix_linear_le_lem_668 (WittSubspaceNs838.convex_measure_eq_lem_882 E hp)) (convex_measure_eq_zero_lem_728 _) (by positivity)
    rw [hR, PolynomialRingsNs1248, Nat.cast_mul] at this
    linarith
  have artin_galois_prop_lem_1946 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.padicValLogPrimeDef ℓ (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) ≤
      ∑ v, A.wittSubspaceDef_534 (E.u v p) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_8050 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln h_sum_hyp_164 : Fin k → ℝ, (∀ v, 0 ≤ h_sum_hyp_164 v) →
      (∀ v, ht p - h_sum_hyp_164 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254 ^ 2 - 4 * k * R ^ 2 * ∑ v, h_sum_hyp_164 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef p)) ^ 2 - E.PolynomialRingsNs1248 ^ 2) + (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 (primeDef p)).integrable_integral_eq_of_tendsto_lem) *
          (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValLogSumDef_2 (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ln v) := by
    intro ln h_sum_hyp_164 pos h
    have := sum_le_lem_1400 E hp hR (ht p) (ln := fun v => padicValLogSumDef_2 (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => h_sum_hyp_164 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have h_sum_hyp_164 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ core_arithmetic_eq_lem_15176 h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) h_sum_hyp_164
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have wittSubspaceDef_534 := (le_abs_self _).trans (log_abs_le_lem_176 (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v) (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v))
    have err := log_le_lem_590 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have convexMeasureDef_696 : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) h_log_hyp_202
    linarith [mul_le_mul_of_nonneg_right (log_abs_le_of_coprime_lem E hc hp v)
        (mul_nonneg (convex_measure_eq_zero_lem_728 (E.z v).matrix_linear_eq_lem_3254) (convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 (primeDef p)).matrix_linear_eq_lem_3254)),
      mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_8050 v) h_log_hyp_202, mul_le_mul_of_nonneg_right convexMeasureDef_696 X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [WittSubspaceNs624.u, core_arithmetic_eq_lem_15176]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, WittSubspaceNs838.log_abs_eq_lem_34 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using h_sum_hyp_164 v
    have main := inf v₀ core_arithmetic_eq_lem_15176 h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.logAbsSumDef_2 (E.convex_measure_eq_lem_120 (primeDef p)) (E.z v₀) (k * R) R = d.logAbsSumDef_2 _ _ E.PolynomialRingsNs1248 (E.R v₀) by rw [PolynomialRingsNs1248, hR]]
    linarith

end ConvexMeasureNs62
end PlacedTensorLiouville
