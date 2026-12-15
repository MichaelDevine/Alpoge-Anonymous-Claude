module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart20
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphEqPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart83

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

def core_arithmetic_le_lem_1038 (c : ℝ) {k : ℕ} (E : h.ArtinGaloisNs1830 k) (Hp : ℕ) : ℝ :=
  c * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (∑ v, h.height_2 (E.z v) +
    ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) + ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp)

theorem sum_le_lem_962 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → CoreArithmeticNs226 L → ℝ, ∀ j < 2 * E.PolynomialRingsNs1248, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (CoreArithmeticNs226 L), ∑ q ∈ s, ε j q * h.galoisLogCardDef q ≤ core_arithmetic_le_lem_1038 h c E Hp) ∧
      -h.sumDef_304 ((E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))).step (E.PolynomialRingsNs1248 - j)) ≤ core_arithmetic_le_lem_1038 h c E Hp ∧
      ∀ (q : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res q.1.P).M k), E.ArtinGaloisNs1788 q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        ConvexMeasureNs2062.convexMeasureDef_34 ((h.res q).red ((E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))).step (E.PolynomialRingsNs1248 - j)))
          ((E'.matrixLinearDef_38.convex_measure_eq_lem_120 (q.1.ι p.1, q.1.ι p.2)).step (E.PolynomialRingsNs1248 - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := ArtinGaloisNs436.artin_galois_le_lem_2966 h
  obtain ⟨c2, norm_le_lem_26, H2⟩ := ArtinGaloisNs436.artin_galois_le_lem_1150 h
  obtain ⟨matrix_linear_eq_lem_12938, hc3, MatrixLinearNs1458⟩ := ArtinGaloisNs436.artin_galois_le_lem_560 h
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426, ArtinGaloisNs2688⟩ := ArtinGaloisNs436.artin_galois_le_lem_1374 h
  obtain ⟨combinatoricsGraphDef_290, h_eq_hyp_3754, PolynomialRingsNs1640⟩ := ArtinGaloisNs436.core_arithmetic_le_lem_4212 h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := PolynomialRingsNs1640 E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have matrix_linear_eq_lem_6442 : j + 1 ≤ 2 * E.PolynomialRingsNs1248 := by omega
  obtain ⟨hε0, h_lt_hyp_750, h_lt_hyp_1670⟩ := hε (j + 1) he1 matrix_linear_eq_lem_6442
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have core_arithmetic_exists_lem_630 := ArtinGaloisNs436.convex_measure_eq_lem_1026 E.toData2 hq j
  have hlb : ∀ c, core_arithmetic_le_lem_1038 h c E Hp = ArtinGaloisNs436.logSumDef_24 h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (h_lt_hyp_750 s).trans (ArtinGaloisNs436.artin_galois_le_lem_960 h ?_ E hHp)
    linarith
  · rw [core_arithmetic_exists_lem_630, hlb]
    have g1 := H1 E (j + 1) he1 matrix_linear_eq_lem_6442
    have g2 := H2 E (j + 1) he1 matrix_linear_eq_lem_6442
    have coreArithmeticDef_2204 := MatrixLinearNs1458 E (j + 1) he1 matrix_linear_eq_lem_6442
    have artin_galois_eq_lem_10278 := ArtinGaloisNs2688 E p Hp hp hHp hp1 hp2 (j + 1) he1 matrix_linear_eq_lem_6442
    have polynomial_rings_eq_lem_4406 := ArtinGaloisNs436.artin_galois_le_lem_254 h norm_le_lem_26 E hHp
    have polynomial_rings_eq_lem_3516 := ArtinGaloisNs436.artin_galois_le_lem_254 h hc3 E hHp
    have mvpoly_poly_eq_lem_1986 := ArtinGaloisNs436.artin_galois_le_lem_2332 h (c := c1) E hHp
    have h_eq_hyp_1778 : (0 : ℝ) ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) + 1 := by positivity
    have matrix_linear_exists_lem_712 : (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * -h.sumDef_304 (E.polynomialRingsDef_1168 (j + 1)) ≤ (2 * (E.PolynomialRingsNs1248 : ℝ) + 1) * ArtinGaloisNs436.IsLogSumLePred2 h c1 E :=
      mul_le_mul_of_nonneg_left g1 h_eq_hyp_1778
    have hsum : ArtinGaloisNs436.logSumDef_24 h (2 * max 1 c1) E Hp + ArtinGaloisNs436.logSumDef_24 h c2 E Hp + ArtinGaloisNs436.logSumDef_24 h matrix_linear_eq_lem_12938 E Hp +
        ArtinGaloisNs436.logSumDef_24 h combinatoricsGraphDef_634 E Hp + ArtinGaloisNs436.logSumDef_24 h combinatoricsGraphDef_290 E Hp =
        ArtinGaloisNs436.logSumDef_24 h (2 * max 1 c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290) E Hp := by
      simp only [ArtinGaloisNs436.artin_galois_eq_lem_4972]
    have core_arithmetic_le_lem_4402 : 0 ≤ ArtinGaloisNs436.logSumDef_24 h combinatoricsGraphDef_290 E Hp := by
      rw [ArtinGaloisNs436.artin_galois_eq_lem_10340]
      have := ArtinGaloisNs436.artin_galois_le_lem_2232 h E hHp
      have : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have h_eq_hyp_2588 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by
      unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
      rw [hE.2.2]
    have h_eq_hyp_1420 := ArtinGaloisNs436.convex_measure_eq_lem_1026 E' hq' j
    rw [h_eq_hyp_2588] at h_eq_hyp_1420
    rw [core_arithmetic_exists_lem_630, h_eq_hyp_1420]
    exact h_lt_hyp_1670 q E' hE hq'

end AnalyticZeroFree.Field.ArtinGaloisNs2278
