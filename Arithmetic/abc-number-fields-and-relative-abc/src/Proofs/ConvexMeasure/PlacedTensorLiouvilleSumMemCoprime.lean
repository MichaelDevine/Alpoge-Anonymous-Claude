module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogLe942
import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphSumsNs
open CoreArithmeticNs3666 MatrixLinearNs110 ConvexMeasureNs2026
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem sum_mem_of_coprime_lem_6 (hp : IsCoprime p.1 p.2) :
    d.D (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -d.deg ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) := by
  have ne := prime_ne_zero_of_coprime_lem ℚ hp
  have sum := d.sum_mem_lem_882 (ConvexMeasureNs.triv A) (convex_measure_prop_lem_1248 E.toData2 E.fin ne) (E.convex_measure_eq_lem_882 ne)
  simp only [d.convex_measure_eq_zero_lem_158, d.convex_measure_eq_lem_5944] at sum
  rw [Finset.sum_neg_distrib, ← CoreArithmeticFieldNs48.sum_mem_lem_2178 _ fun a => d.deg ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step a)]
  exact sum

theorem card_prop_lem_98 (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : PolynomialRingsNs6 E P) :
    dist (A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))) (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      ConvexMeasureNs2062.convexMeasureDef_34 (A.red P ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))) ((E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (E.PolynomialRingsNs1248 - j)) := by
  have ne : primeDef p ≠ 0 := prime_ne_zero_of_coprime_lem ℚ hp
  have ne' := prime_ne_zero_of_coprime_lem (PrimeZmodPrimeStruct P) hp
  have hx : ConvexMeasureNs1194 (A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))) 1 E.PolynomialRingsNs1248 := abs_sum_integral_mem_lem_2 P (convex_measure_iff_lem_166.2 (E.convex_measure_eq_lem_882 ne))
  have hy : ConvexMeasureNs1194 (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)) 1 E.PolynomialRingsNs1248 := convex_measure_iff_lem_166.2 (convex_measure_eq_lem_2842 E E' ▸ E'.1.convex_measure_eq_lem_882 ne')
  have mean : (A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))).integrable_integral_eq_of_tendsto_lem = (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).integrable_integral_eq_of_tendsto_lem := by
    simp only [E.sum_eq_lem_2154 ne, E'.1.sum_eq_lem_2154 ne', E'.2.2.1, convex_measure_eq_lem_1674]
  have law := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 mean, sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hy.computable_exists_lem_38.low a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact le_top))
    (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hx.2.2 a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [CoreArithmeticFieldNs48.sum_mem_lem_2178 _ fun a =>
    ConvexMeasureNs2062.rel ((A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))).step a) ((E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact ConvexMeasureNs2062.tendsto_le_lem_20 _ _

theorem discr_log_abs_le_lem_54 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.PolynomialRingsNs1248 * artinGaloisDef_40 d E C₀ p) ≤ d.logSumDef_4 C E p := by
  have hD : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.convex_measure_eq_zero_lem_348 (E.fin v)
  have hh := log_height_le_lem_88 p
  have hL : 0 ≤ Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * (E.PolynomialRingsNs1248 + 1))
  rw [ConvexMeasureNs62.logSumDef_4, artinGaloisDef_40, ArtinGaloisStruct12]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · have : 0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 (CoreArithmeticFieldNs48.convex_measure_eq_zero_lem_708 E hR)
  have hR' : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.one_le_cast.2 hR
  have log : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h_log_le_hyp_368 : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2 * E.H * E.PolynomialRingsNs1248) = L₀, Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) = L,
    ht p = h at *
  generalize (E.PolynomialRingsNs1248 : ℝ) = R at *
  calc 2 * (2 * R * ((2 * R + 1) * (2 * (D + C₀ * R ^ 2 * L₀)) + (104 * (R + 1) ^ 2 * L + 2 * (R + 1) * h)))
      ≤ 2 * (2 * (R + 1) * ((2 * (R + 1)) * (2 * (D + C₀ * (R + 1) ^ 2 * L)) +
        (104 * ((R + 1) * (R + 1) ^ 2) * L + 2 * ((R + 1) * (R + 1) ^ 2) * h))) := by
        gcongr <;> nlinarith
    _ = (R + 1) ^ 2 * (16 * D + (R + 1) ^ 2 * ((16 * C₀ + 416) * L + 8 * h)) := by ring
    _ ≤ (R + 1) ^ 2 * (C * D + (R + 1) ^ 2 * (C * L + C * h)) := by gcongr <;> linarith
    _ = _ := by ring

theorem log_prime_le_of_coprime_lem_2 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (artinGaloisDef_1432 : d.IsLogPrimeSumExistsPred4 C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) ≤ d.logSumDef_4 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.logSumDef_4 C E p) ∧
      ∀ P (E' : Data2 (A.res P).M k), E.ArtinGaloisNs1788 P E' →
        dist (A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))) (E'.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * err P := by
  choose! ε schemes_curves_prop_lem_482 using fun j (hj : j ∈ Finset.range (2 * E.PolynomialRingsNs1248)) => core_arithmetic_exists_of_coprime_lem_10 d E artinGaloisDef_1432 hp (Finset.mem_range.1 hj)
  have total : ∀ {f : ℕ → ℝ}, (∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), f j ≤ artinGaloisDef_40 d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), f j ≤ d.logSumDef_4 C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [discr_log_abs_le_lem_54 d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (schemes_curves_prop_lem_482 j hj).nonneg P), fun s => ?_,
    fun P E' h => (card_prop_lem_98 E hp ⟨E', h⟩).trans ?_⟩
  · have val_exists_of_sum_lem_8 := total fun j hj => (schemes_curves_prop_lem_482 j hj).log_prime_sum_le_lem_22
    rw [← sum_mem_of_coprime_lem_6 d E hp] at val_exists_of_sum_lem_8
    linarith [d.convex_measure_eq_zero_lem_348 (convex_measure_prop_lem_1248 E.toData2 E.fin (show primeDef p ≠ 0 from prime_ne_zero_of_coprime_lem ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (schemes_curves_prop_lem_482 j hj).log_card_sum_le_lem_2 s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (schemes_curves_prop_lem_482 j hj).sum_ne_zero_of_abs_lem P ⟨E', h⟩

end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
