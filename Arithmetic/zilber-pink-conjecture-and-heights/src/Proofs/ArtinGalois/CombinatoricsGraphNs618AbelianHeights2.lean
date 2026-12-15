module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def abelianHeightsDef_2 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ) : ℝ :=
  ∑ v, h.height_2 (E.z v) + ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) +
    ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp

def logSumDef_24 (c : ℝ) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ) : ℝ :=
  c * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (∑ v, h.height_2 (E.z v) +
    ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) + ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp)

def IsLogSumLePred2 (c : ℝ) {k : ℕ} (E : h.ArtinGaloisNs1830 k) : ℝ :=
  ∑ v, h.height_2 (E.z v) + c * ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1))

theorem log_sum_le_lem_48 {k : ℕ} (E : h.ArtinGaloisNs1830 k) : 0 ≤ ∑ v, h.height_2 (E.z v) :=
  Finset.sum_nonneg fun v _ => h.sum_le_lem_770 (E.fin v)

theorem log_le_lem_1036 {k : ℕ} (E : h.ArtinGaloisNs1830 k) : 0 ≤ Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := by
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  nlinarith

theorem artin_galois_le_lem_2232 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {Hp : ℕ} (hHp : 1 ≤ Hp) : 0 ≤ abelianHeightsDef_2 h E Hp := by
  have h0 := log_sum_le_lem_48 h E
  have h1 := log_le_lem_1036 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  unfold abelianHeightsDef_2
  positivity

theorem artin_galois_eq_lem_10340 (c : ℝ) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ) :
    logSumDef_24 h c E Hp = c * ((E.PolynomialRingsNs1248 : ℝ) + 1) * abelianHeightsDef_2 h E Hp := rfl

theorem artin_galois_le_lem_960 {c c' : ℝ} (hc : c ≤ c') {k : ℕ} (E : h.ArtinGaloisNs1830 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    logSumDef_24 h c E Hp ≤ logSumDef_24 h c' E Hp := by
  rw [artin_galois_eq_lem_10340, artin_galois_eq_lem_10340]
  have := artin_galois_le_lem_2232 h E hHp
  have h3 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have : 0 ≤ ((E.PolynomialRingsNs1248 : ℝ) + 1) * abelianHeightsDef_2 h E Hp := by positivity
  nlinarith

theorem artin_galois_le_lem_254 {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (E : h.ArtinGaloisNs1830 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    logSumDef_24 h c E 1 ≤ logSumDef_24 h c E Hp := by
  rw [artin_galois_eq_lem_10340, artin_galois_eq_lem_10340]
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have : abelianHeightsDef_2 h E 1 ≤ abelianHeightsDef_2 h E Hp := by
    unfold abelianHeightsDef_2
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
    nlinarith
  have : 0 ≤ c * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left ‹_› this

theorem artin_galois_eq_lem_4972 (c c' : ℝ) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ) :
    logSumDef_24 h c E Hp + logSumDef_24 h c' E Hp = logSumDef_24 h (c + c') E Hp := by
  rw [artin_galois_eq_lem_10340, artin_galois_eq_lem_10340, artin_galois_eq_lem_10340]; ring

theorem artin_galois_le_lem_2332 {c : ℝ} {k : ℕ} (E : h.ArtinGaloisNs1830 k) {Hp : ℕ} (hHp : 1 ≤ Hp) :
    (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * IsLogSumLePred2 h c E ≤ logSumDef_24 h (2 * max 1 c) E Hp := by
  rw [artin_galois_eq_lem_10340]
  have h0 := log_sum_le_lem_48 h E
  have h1 := log_le_lem_1036 h E
  have h2 : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
  have h3 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ max 1 c := le_max_left _ _
  have matrix_eq_lem_588 : c ≤ max 1 c := le_max_right _ _
  have hg : IsLogSumLePred2 h c E ≤ max 1 c * abelianHeightsDef_2 h E Hp := by
    unfold IsLogSumLePred2 abelianHeightsDef_2
    have a1 : ∑ v, h.height_2 (E.z v) ≤ max 1 c * ∑ v, h.height_2 (E.z v) := by nlinarith
    have a2 : c * ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≤
        max 1 c * (((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1))) := by
      have : 0 ≤ ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := by positivity
      nlinarith
    have a3 : 0 ≤ max 1 c * (((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp) := by positivity
    nlinarith
  have hb := artin_galois_le_lem_2232 h E hHp
  have hg0 : 0 ≤ IsLogSumLePred2 h c E ∨ IsLogSumLePred2 h c E < 0 := le_or_gt _ _
  rcases hg0 with hg0 | hg0
  · calc (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * IsLogSumLePred2 h c E ≤ (2 * ((E.PolynomialRingsNs1248 : ℝ) + 1)) * IsLogSumLePred2 h c E := by nlinarith
      _ ≤ (2 * ((E.PolynomialRingsNs1248 : ℝ) + 1)) * (max 1 c * abelianHeightsDef_2 h E Hp) := by
          apply mul_le_mul_of_nonneg_left hg; positivity
      _ = 2 * max 1 c * ((E.PolynomialRingsNs1248 : ℝ) + 1) * abelianHeightsDef_2 h E Hp := by ring
  · have : 0 ≤ 2 * max 1 c * ((E.PolynomialRingsNs1248 : ℝ) + 1) * abelianHeightsDef_2 h E Hp := by positivity
    nlinarith

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
