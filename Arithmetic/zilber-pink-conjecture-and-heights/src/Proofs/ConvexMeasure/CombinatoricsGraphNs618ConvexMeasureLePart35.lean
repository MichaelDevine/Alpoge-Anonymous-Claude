module
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.CoreArithmetic.FieldCoreArithmetic1148
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart42
public import Proofs.MatrixLinear.CombinatoricsGraphNs618IntegralLe138Part2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart18

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem convex_measure_le_lem_394 (𝔟 : MatrixLinearNs1896 M) (s : O) (E : ℝ) : 0 ≤ B.IsConvexMeasureLePred90 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem zmod_le_lem_38 {ι : O →+* PrimeZmodPrimeStruct P} {PolynomialRingsNs1156 : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)} (Z : CoreArithmeticNs2216 B ι PolynomialRingsNs1156) {k : ℕ} (D : Data2 M k)
    (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q) {u u' : O} (h_step_hyp_24928 : u - u' ∈ 𝔓)
    (hu : D.MatrixLinearNs2764 (algebraMap O 𝔽 u, 1)) (hu' : D.MatrixLinearNs2764 (algebraMap O 𝔽 u', 1)) :
    dist (B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 u, 1)).matrix_linear_eq_lem_3254))
        (B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 u', 1)).matrix_linear_eq_lem_3254)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * Z.CoreArithmeticNs28 D.matrixLinearDef_38 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q / (q * k) +
        20 * (R₀ + 1)) := by
  obtain ⟨i, hi⟩ := B.integral_le_lem_70 Z D u hq (R₀ + 1)
  set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
  set CoreArithmeticNs1678 : ℝ := Z.CoreArithmeticNs28 D.matrixLinearDef_38 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q with h_step_hyp_55274
  set I : ℝ := ∫ a, B.IsConvexMeasureLePred90 (D.matrixLinearDef_38.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ)) with hI
  set AbelianHeightsNs314 : ℝ := (4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * ((R₀ + 1 : ℕ) : ℝ) * CoreArithmeticNs1678) / q with h_step_hyp_16512
  set S : ℝ := 4 * R₀ + 2 * AbelianHeightsNs314 / k with hS
  have hI0 : 0 ≤ I := integral_nonneg fun a => B.convex_measure_le_lem_394 _ _ _
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_mem_hyp_2086 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS0 : 0 ≤ S := by
    have : 0 ≤ AbelianHeightsNs314 := le_trans hI0 hi
    positivity
  have h_step_hyp_1450 : ((P : ℕ) : O) ∈ 𝔓 := by
    rw [← Z.ker, RingHom.mem_ker, map_natCast]
    exact CharP.cast_eq_zero _ _
  have side : ∀ t : O, s - t ∈ 𝔓 → D.MatrixLinearNs2764 (algebraMap O 𝔽 t, 1) →
      dist (B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 t, 1)).matrix_linear_eq_lem_3254))
        (B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)).matrix_linear_eq_lem_3254)) ^ 2 ≤ S := by
    intro t hP ht
    by_cases hst : s = t
    · rw [hst, dist_self]
      simpa using hS0
    · refine le_trans (B.integral_le_lem_138 D hk hR hst hP ht) ?_
      rw [hS]
      gcongr
  have h1 := side u (by rw [hs]; simpa using Ideal.mul_mem_right _ _ h_step_hyp_1450) hu
  have h2 := side u' (by
    have : s - u' = (u - u') + ((P : ℕ) : O) * ((i : ℕ) : O) := by rw [hs]; ring
    rw [this]; exact Ideal.add_mem _ h_step_hyp_24928 (Ideal.mul_mem_right _ _ h_step_hyp_1450)) hu'
  set contDef_48 := B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 u, 1)).matrix_linear_eq_lem_3254)
  set h_eq_hyp_5266 := B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 u', 1)).matrix_linear_eq_lem_3254)
  set xs := B.norm_iff_lem.nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)).matrix_linear_eq_lem_3254)
  have h_eq_hyp_6180 : dist contDef_48 h_eq_hyp_5266 ≤ dist contDef_48 xs + dist h_eq_hyp_5266 xs := by
    simpa [dist_comm xs h_eq_hyp_5266] using dist_triangle contDef_48 xs h_eq_hyp_5266
  have hsq : dist contDef_48 h_eq_hyp_5266 ^ 2 ≤ 4 * S := by
    have ha := dist_nonneg (x := contDef_48) (y := xs)
    have hb := dist_nonneg (x := h_eq_hyp_5266) (y := xs)
    have h0 := dist_nonneg (x := contDef_48) (y := h_eq_hyp_5266)
    nlinarith [sq_nonneg (dist contDef_48 xs - dist h_eq_hyp_5266 xs)]
  refine le_trans hsq ?_
  have h_eq_hyp_1778 : (D.PolynomialRingsNs1248 : ℝ) ≤ k * R₀ := by exact_mod_cast sum_le_lem_672 D hR
  have hsplit : 2 * AbelianHeightsNs314 / k = 8 * q * D.PolynomialRingsNs1248 / k + 4 * (R₀ + 1) * CoreArithmeticNs1678 / (q * k) := by
    rw [h_step_hyp_16512]; push_cast; field_simp; ring
  have h_dvd_hyp_98 : 8 * q * (D.PolynomialRingsNs1248 : ℝ) / k ≤ 8 * q * R₀ := by
    rw [div_le_iff₀ h_lt_hyp_660]; nlinarith
  have h_step_hyp_14068 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  rw [hS, hsplit]
  linarith

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
