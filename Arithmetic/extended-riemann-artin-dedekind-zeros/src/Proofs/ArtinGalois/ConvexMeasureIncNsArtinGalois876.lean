module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.ConvexMeasureIncNsConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureBasicNs2BasicConvexMeasureEq

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem artin_galois_prop_lem_876 {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_step_hyp_306 : (y, u) ∈ 𝒢) (h_le_hyp_5110 : ConvexMeasureConeNs14 y) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : towerBound → Γ} {T' : towerBound → Δ}
    (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T')) (h_step_hyp_5276 : ConvexMeasureConeNs2 T y) (h_step_hyp_17190 : ConvexMeasureConeNs2 T' z) (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (v : S.R.F) (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 T' v)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (h_card_lt_hyp : 2 * N * (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z) ≤ ρ)
    (h_le_hyp_2508 : PolynomialRingsNs1660 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_norm_le_hyp_36 : PolynomialRingsNs1660 h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    tensorLiouvilleDef_126 (S.zmodZmodDef (y ⊞₂ z)) v ≤ tensorLiouvilleDef_126 (S.zmodZmodDef z) v + norm_integral_eq_of_measurable_lem v * (norm_integral_eq_of_measurable_lem y / √N + 4 * N * √(N * γ)) := by
  obtain ⟨g, I, I', hd, hI, hI'⟩ := CoreArithmeticNs3634.disjoint_exists_lem_48 (ConvexMeasureNs344.convex_measure_eq_lem_6820 hT)
  have hy' : ConvexMeasureConeNs26 I (g • y) := (h_step_hyp_5276.smul g).convex_measure_prop_lem_1182 hI
  have hz' : ConvexMeasureConeNs26 I' (g • z) := (h_step_hyp_17190.smul g).convex_measure_prop_lem_1182 hI'
  have hv' : ConvexMeasureConeNs26 I' (g • v) := (core_arithmetic_eq_lem_15176.smul g).convex_measure_prop_lem_1182 hI'
  have h_le_hyp_1140 : ∀ {r o : ℝ} {x : h.W.M.F}, PolynomialRingsNs1660 h.toExt r o x → PolynomialRingsNs1660 h.toExt r o (g • x) := by
    rintro r o x ⟨x₀, h1, h2⟩
    refine ⟨g • x₀, ?_, ?_⟩
    · rw [ConvexMeasureNs210.convex_measure_eq_lem_14 h.W]; exact ConvexMeasureBasicNs2.galois_le_lem_8 h.toExt g h1
    · rw [_root_.dist_smul]; exact h2
  have h_norm_le_hyp_160 : (g • z).integrable_integral_eq_of_tendsto_lem = 0 := by rw [ConvexMeasureNs210.convex_measure_eq_lem_14 h.W, ConvexMeasureNs210.convex_measure_eq_lem_6816]; exact hz
  have h_eq_hyp_8556 : norm_integral_eq_of_measurable_lem (g • v) = norm_integral_eq_of_measurable_lem v := by
    unfold norm_integral_eq_of_measurable_lem
    conv_lhs => rw [← convex_measure_eq_zero_lem_972 (X := S.R.F) g]
    exact _root_.dist_smul g v 0
  have key := ArtinGaloisNs2302.artin_galois_prop_of_disjoint_lem_4 S hS h𝒢 (h𝒢 g y u h_step_hyp_306) (h_le_hyp_5110.g g) hd hy' hz' (g • v) hv' h_norm_le_hyp_160 N hN hγ
    (by rw [ArtinGaloisNs276.convex_measure_mem_lem_478, ArtinGaloisNs276.convex_measure_mem_lem_478]; exact h_card_lt_hyp) (h_le_hyp_1140 h_le_hyp_2508) (h_le_hyp_1140 h_norm_le_hyp_36)
  rw [← convex_measure_eq_lem_3814, convex_measure_eq_lem_1212 S, convex_measure_eq_lem_1212 S, convex_measure_eq_lem_3466, convex_measure_eq_lem_3466, h_eq_hyp_8556, ArtinGaloisNs276.convex_measure_mem_lem_478] at key
  exact key

end ArtinDedekindLSeries.ConvexMeasureIncNs
