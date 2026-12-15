module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def ArtinGaloisNs718 (ω : ConvexMeasureNs10) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.CoreArithmeticNs198 Y ζ ∧ w.ArtinGaloisNs846 ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.artinGaloisDef_1328 ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.artinGaloisDef_1328 * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.artinGaloisDef_1328 * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.matrix_linear_exists_lem_470 P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.matrix_linear_exists_lem_470 P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.matrix_linear_exists_lem_470 P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem ArtinGaloisNs718.mono {ω : ConvexMeasureNs10} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.ArtinGaloisNs718 ω Y ζ) :
    w.ArtinGaloisNs718 ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_eq_hyp_2418, hP⟩ := h
  refine ⟨fun P h_step_hyp_36616 => ⟨(hT P h_step_hyp_36616).1, (hT P h_step_hyp_36616).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_eq_hyp_2418,
    fun P h_step_hyp_36616 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨coeff_ne_zero_of_val_lem, u, hu, h1, h2⟩ := hP P h_step_hyp_36616
    exact ⟨coeff_ne_zero_of_val_lem, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem ArtinGaloisNs718.core_arithmetic_exists_lem_36 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ} (h : w.ArtinGaloisNs718 ω Y ζ) : ω.CoreArithmeticNs198 Y ζ := h.1

theorem ArtinGaloisNs718.artin_galois_le_lem_506 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ : ℝ} (h : w.ArtinGaloisNs718 ω Y ζ) : w.ArtinGaloisNs846 ω := h.2.1

def ArtinGaloisNs2642 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (T' : ℝ) : Prop :=
  ArtinGaloisNs1314 c sc g T' ∧ w.ArtinGaloisNs718 sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.artinGaloisDef_1328 ^ 10 ≤ T'

def ArtinGaloisNs1530 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) : Prop := ConvexMeasureNs326 c sc g ∧ w.ArtinGaloisNs2642 c sc g sc.T

theorem ArtinGaloisNs2642.convex_measure_prop_lem_1146 {c c' : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {T' : ℝ} (hW : w.ArtinGaloisNs2642 c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.ArtinGaloisNs2642 c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩, h_step_hyp_55688, prop_fld_2202⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_mem_hyp_3552 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ h_mem_hyp_3552 hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, core_arithmetic_eq_lem_23628, fun P hP => ?_, h_dvd_hyp_98⟩, ArtinGaloisNs718.mono w hinv h_step_hyp_55688, prop_fld_2202⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
