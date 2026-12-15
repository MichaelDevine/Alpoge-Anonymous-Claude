module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CoreArithmeticLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1762
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field AnalyticZeroFree.CombinatoricsGraphNs556

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_exists_of_log_card_lem (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ} (ζ : w.ArtinGaloisNs814 sc.ω β q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he : e ≤ sc.e) (hτ : sc.τ ≤ τ) (hε : ε ≤ sc.e) (core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sc.ω) (hs : ConvexMeasureNs1910 sc.n a)
    (hl : ∀ m μ, a m μ ≤ 1) (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (h_eq_hyp_4374 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) (diff_on_diff_exists_lem_8 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T) :
    ∃ J : w.ConvexMeasureNs1206 sc β q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', core_arithmetic_prop_lem_2620, hs, hl, hsupp, h_eq_hyp_4374, diff_on_diff_exists_lem_8⟩, h⟩

theorem artin_galois_le_lem_1774 {d Y B : ℝ} {k : ℕ} (hd : 1 ≤ d) (hY : 0 ≤ Y) (hB : 1 ≤ B) :
    Y * B ^ k ≤ d * Y * B ^ (k + 2) := by
  have h1 : B ^ k ≤ B ^ (k + 2) := pow_le_pow_right₀ hB (by omega)
  have h2 : 0 ≤ Y * B ^ (k + 2) := mul_nonneg hY (pow_nonneg (by linarith) _)
  calc Y * B ^ k ≤ Y * B ^ (k + 2) := mul_le_mul_of_nonneg_left h1 hY
    _ ≤ d * (Y * B ^ (k + 2)) := le_mul_of_one_le_left h2 hd
    _ = d * Y * B ^ (k + 2) := by ring

def artinGaloisDef_1518 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (core_arithmetic_le_lem_5402 sc.artin_galois_le_lem_1846)
  artin_galois_le_lem_1846 := (sc.artin_galois_le_lem_1846).trans (core_arithmetic_le_lem_5402 sc.artin_galois_le_lem_1846)
  polynomial_rings_le_lem_1844 := by
    have := (combinatorics_graph_le_lem_150 sc.artin_galois_le_lem_1846 hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _)
  tot_deg_le_lem_36 := combinatorics_graph_le_lem_922 sc.artin_galois_le_lem_1846 cS
  core_arithmetic_lt_lem_244 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _)
  prop_fld_2020 := combinatorics_graph_le_lem_1776 sc.artin_galois_le_lem_1846 cS
  prop_fld_1558 := hΛ

def artinGaloisDef_1244 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (by linarith [sc.artin_galois_le_lem_1846])
  artin_galois_le_lem_1846 := by linarith [sc.artin_galois_le_lem_1846]
  polynomial_rings_le_lem_1844 := by
    have := (combinatorics_graph_le_lem_150 sc.artin_galois_le_lem_1846 hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _)
  tot_deg_le_lem_36 := (combinatorics_graph_le_lem_2344 sc.artin_galois_le_lem_1846 cS).1
  core_arithmetic_lt_lem_244 := lt_min sc.core_arithmetic_lt_lem_244 (inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _))
  prop_fld_2020 := (min_le_right _ _).trans (combinatorics_graph_le_lem_2344 sc.artin_galois_le_lem_1846 cS).2
  prop_fld_1558 := hΛ

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1762
